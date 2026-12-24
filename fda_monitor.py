import requests
import yfinance as yf
from bs4 import BeautifulSoup
import time
import re
import io
import os
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timezone, timedelta
import feedparser
from deep_translator import GoogleTranslator
import pytz

# --- 配置 ---
TG_TOKEN = os.environ.get('TG_TOKEN')
TG_CHAT_ID = os.environ.get('TG_CHAT_ID')
ID_FILE = "last_fda_ids.txt"
LAST_SUCCESS_FILE = "last_success_date_drug.txt"

MAPPING = {
    "prnewswire.com": "PRNewswire",
    "globenewswire.com": "GlobeNewswire",
    "businesswire.com": "BusinessWire",
    "bloomberg.com": "彭博社",
    "reuters.com": "路透社",
    "stocktitan.net": "StockTitan"
}

# 设置美东时区
ET_TZ = pytz.timezone('US/Eastern')

def convert_date_to_chinese(date_str):
    try:
        # 兼容两种格式：详情页的 MM/DD/YYYY 和列表页的 Month DD, YYYY
        if "/" in date_str:
            dt = datetime.strptime(date_str, "%m/%d/%Y")
        else:
            dt = datetime.strptime(date_str, "%B %d, %Y")
        return dt.strftime("%Y年%m月%d日").replace("年0", "年").replace("月0", "月")
    except:
        return date_str

def get_detailed_action_date(appl_no):
    url = f"https://www.accessdata.fda.gov/scripts/cder/daf/index.cfm?event=overview.process&ApplNo={appl_no}"
    try:
        # 增加一点延时，防止触发反爬或页面加载不全
        time.sleep(1.0) 
        resp = requests.get(url, headers={'User-Agent': 'Mozilla/5.0'}, timeout=15)
        soup = BeautifulSoup(resp.text, 'html.parser')
        
        all_dates = []
        
        # 同时扫描“原始获批”和“补充申请”两个表格，因为最新的变动通常在 Supplement 中
        table_ids = ['exampleApplOrig', 'exampleApplSuppl']
        
        for table_id in table_ids:
            table = soup.find('table', id=table_id)
            if table and table.find('tbody'):
                # 遍历所有行
                for row in table.find('tbody').find_all('tr'):
                    # 日期通常是每一行的第一个 td
                    date_td = row.find('td')
                    if date_td:
                        date_str = date_td.get_text(strip=True)
                        try:
                            # 将日期字符串转为 datetime 对象以便比较
                            dt = datetime.strptime(date_str, "%m/%d/%Y")
                            all_dates.append(dt)
                        except ValueError:
                            continue
        
        if all_dates:
            # 选出所有日期中最新的一个
            latest_date = max(all_dates)
            return latest_date.strftime("%m/%d/%Y")
            
    except Exception as e:
        print(f"日期解析异常: {e}")
    return None



# ============================================================
# 公司认亲第一层 SEC 名单 + 第二层子公司别名表（2026-12-24 新增）
# 现有 Yahoo 搜索逻辑保留不动，只在这两层都没命中时才走它。
# 第一层：SEC company_tickers.json 法定名称整词精确匹配；
# 第二层：已知子公司 -> 母公司 ticker 别名表（新子公司名往这里补）。
# ============================================================
_SEC_TICKERS_CACHE = None

# 子公司/旧名 -> 母公司 ticker（只收明确对应关系，不猜）
SUBSIDIARY_ALIASES = {
    "novartis pharma": "NVS",
    "janssen": "JNJ",
    "janssen pharma": "JNJ",
    "merck sharp dohme": "MRK",
    "astrazeneca pharma": "AZN",
    "glaxosmithkline": "GSK",
    "sanofi aventis": "SNY",
    "teva pharma": "TEVA",
    "teva pharma usa": "TEVA",
    "pfizer ireland": "PFE",
    "boehringer ingelheim": None,   # 未上市，明确不匹配
    "ascent pharma": None,         # 未上市仿制药公司，勿配 AAPG/ASTI
}

_NAME_SUFFIXES = {
    "INC", "CORP", "CORPORATION", "LTD", "LLC", "CO", "COMPANY", "PLC",
    "GMBH", "SAS", "AG", "SE", "SA", "NV", "BV", "LP", "LLP", "THE",
    "AND", "&", "GROUP", "HOLDINGS", "HOLDING", "INTERNATIONAL", "INTL",
}

_TOKEN_CANON = {"PHARM": "PHARMA", "PHARMS": "PHARMA",
                "PHARMACEUTICAL": "PHARMA", "PHARMACEUTICALS": "PHARMA"}

def _name_tokens(name):
    toks = [t for t in re.split(r'[^A-Z0-9]+', (name or '').upper()) if t]
    return [_TOKEN_CANON.get(t, t) for t in toks if t not in _NAME_SUFFIXES]

def _sec_tickers():
    global _SEC_TICKERS_CACHE
    if _SEC_TICKERS_CACHE is None:
        try:
            r = requests.get(
                "https://www.sec.gov/files/company_tickers.json",
                headers={"User-Agent": "FDA monitor research contact@example.com"},
                timeout=20)
            r.raise_for_status()
            _SEC_TICKERS_CACHE = list(r.json().values())
        except Exception as e:
            print(f"⚠️ SEC名单拉取失败，跳过第一层: {e}")
            _SEC_TICKERS_CACHE = []
    return _SEC_TICKERS_CACHE

def _sec_or_alias_ticker(company_name):
    """返回 (ticker, 命中层) 或 (None, None)；别名表标 None 表示明确未上市。"""
    core = " ".join(_name_tokens(company_name)).lower()
    # 第二层先查明确未上市/子公司，避免 SEC 层同名误配
    for alias, ticker in SUBSIDIARY_ALIASES.items():
        if core == alias or core.startswith(alias + " "):
            return ticker, "alias"
    # 第一层：SEC 法定名 token 集合与申请公司名完全一致才算命中
    want = set(_name_tokens(company_name))
    if len(want) >= 1:
        for row in _sec_tickers():
            if set(_name_tokens(row.get("title", ""))) == want:
                return row.get("ticker"), "sec"
    return None, None

def _stock_data_for_ticker(ticker):
    stock = yf.Ticker(ticker)
    info = stock.info
    fast = stock.fast_info
    price, mcap = fast.last_price, fast.market_cap
    if not price or not mcap or price <= 0 or mcap <= 0:
        return None
    return {"ticker": ticker,
            "name": (info.get('shortName') or info.get('longName') or ticker).upper(),
            "price": price, "market_cap": mcap / 1e9}

def get_verified_stock_data(company_name):
    # 第一/二层优先：SEC 精确匹配或子公司别名命中直接用，
    # 明确未上市（别名表标 None）直接判无股票，不再走 Yahoo 模糊搜索；
    # 两层都没命中才落到原有 Yahoo 逻辑（保留不动）。
    _ticker, _layer = _sec_or_alias_ticker(company_name)
    if _layer == "alias" and _ticker is None:
        print(f"⏩ {company_name} 在别名表中标为未上市，跳过")
        return None
    if _ticker:
        try:
            data = _stock_data_for_ticker(_ticker)
            if data:
                print(f"✅ {_layer}层匹配: {company_name} -> {_ticker}")
                return data
        except Exception as e:
            print(f"⚠️ {_layer}层 ticker {_ticker} 行情获取失败，落回原逻辑: {e}")

    try:
        # 1. 公司名称预处理
        core_name = re.sub(
            r'(?i)\b(inc|corp|ltd|llc|co|company|plc|gmbh|sas|ag|se|s\.a\.s)\b|\.',
            '',
            company_name
        ).strip()

        # 2. 建立多个备用搜索词
        words = core_name.split()

        search_terms = [
            company_name,
            core_name,
            " ".join(words[:2]),
            words[0] if words else ""
        ]

        # 去重并去除空字符串
        search_terms = list(dict.fromkeys(
            q.strip() for q in search_terms if q.strip()
        ))

        # 3. 已知公司名称的直接Ticker兜底
        # 只补充明确对应的公司，不根据模糊名称随意认定母公司
        normalized = company_name.lower()

        direct_tickers = []
        if "teva" in normalized:
            direct_tickers.append("TEVA")

        # 4. 先加入直接匹配结果
        quotes = [
            {"symbol": ticker}
            for ticker in direct_tickers
        ]

        # 5. 多轮Yahoo Finance搜索
        search_errors = []

        for query in search_terms:
            try:
                search = yf.Search(
                    query,
                    max_results=10,
                    enable_fuzzy_query=True
                )

                if search.quotes:
                    print(
                        f"🔎 Yahoo搜索成功: {company_name} "
                        f"| 查询词: {query} "
                        f"| 结果数: {len(search.quotes)}"
                    )
                    quotes.extend(search.quotes)
                else:
                    print(f"⚠️ Yahoo搜索无结果: {query}")

            except Exception as e:
                print(f"⚠️ Yahoo搜索异常 [{query}]: {e}")
                search_errors.append(str(e))

        # 6. Ticker去重
        unique_quotes = {}
        for quote in quotes:
            ticker = quote.get("symbol")
            if ticker:
                unique_quotes[ticker] = quote

        if not unique_quotes:
            if search_errors:
                raise RuntimeError(
                    f"Yahoo Finance多轮搜索均未能正常完成: "
                    f"{company_name}; {search_errors}"
                )

            print(f"⚠️ Yahoo Finance所有搜索词均无结果: {company_name}")
            return None

        # 7. 逐个验证候选股票
        for ticker, quote in unique_quotes.items():
            try:
                # 保留原来的非美股后缀过滤规则
                if "." in ticker and not any(
                    ext in ticker for ext in ["PK", "OB"]
                ):
                    continue

                stock = yf.Ticker(ticker)
                info = stock.info

                currency = info.get(
                    'currency',
                    info.get('financialCurrency', '')
                )
                sector = info.get('sector', '')

                # 保留原来的行业和货币过滤
                if sector != 'Healthcare' or currency != 'USD':
                    continue

                # 公司名称匹配：优先使用搜索结果中的名称
                short_name = (
                    quote.get('shortname')
                    or quote.get('longname')
                    or info.get('shortName')
                    or info.get('longName')
                    or ''
                ).upper()

                # 公司名称匹配：整词匹配，禁止子串命中
                # （教训 2026-12-24：Ascent Pharms 的首词 ASCENT 子串命中
                #  Ascentage Pharma 的 ASCENTAGE，误配 $AAPG）
                def _tokens(name):
                    return [t for t in re.split(r'[^A-Z0-9]+', name.upper()) if t]

                def _word_hit(word, cand_tokens, allow_prefix=False):
                    w = word.upper().rstrip('S')
                    for t in cand_tokens:
                        if t.rstrip('S') == w:
                            return True
                        # 前缀匹配只用于后续词（PHARM~PHARMACEUTICALS），
                        # 首词必须整词相等，ASCENT 不得命中 ASCENTAGE
                        if allow_prefix and len(w) >= 5 and t.startswith(w):
                            return True
                    return False

                cand_tokens = _tokens(short_name)
                core_words = [w for w in words if len(w) >= 3]
                if not core_words or not _word_hit(core_words[0], cand_tokens):
                    continue
                # 核心名有第二个实词时，至少再命中一个，防同首词异公司
                if len(core_words) >= 2 and not any(
                        _word_hit(w, cand_tokens, allow_prefix=True)
                        for w in core_words[1:]):
                    continue

                # 获取股价和市值
                try:
                    fast_info = stock.fast_info
                    price = fast_info.last_price
                    market_cap = fast_info.market_cap

                    if price is None or market_cap is None:
                        print(f"⚠️ {ticker} 缺少股价或市值数据")
                        continue

                    if price <= 0 or market_cap <= 0:
                        print(f"⚠️ {ticker} 股价或市值数据无效")
                        continue

                except Exception as e:
                    print(f"⚠️ {ticker} 股价或市值获取失败: {e}")
                    continue

                print(
                    f"✅ 公司匹配成功: {company_name} "
                    f"-> {ticker} ({short_name})"
                )

                return {
                    "ticker": ticker,
                    "name": short_name,
                    "price": price,
                    "market_cap": market_cap / 1e9
                }

            except Exception as e:
                print(f"⚠️ 候选股票验证失败 [{ticker}]: {e}")
                continue

        print(f"⚠️ {company_name} 没有符合现有筛选条件的股票")
        return None

    except Exception as e:
        print(
            f"❌ 股票检索异常 [{company_name}]: "
            f"{type(e).__name__}: {e}"
        )
        raise


def investigate_first_announcement(symbol, company_name, start_date_str):
    """
    搜寻最早的一条官宣新闻，并返回推送状态文本
    """
    print(f"🔎 正在核实 ${symbol} 的首发官宣...")
    
    # 计算一个月前的时间基准点
    one_month_ago = datetime.now(timezone.utc) - timedelta(days=30)
    
    start_dt = datetime.strptime(start_date_str, "%m/%d/%Y").replace(tzinfo=timezone.utc)
    found_news = []
    headers = {'User-Agent': 'Mozilla/5.0'}

    try:
        ticker_obj = yf.Ticker(symbol)
        cik = str(ticker_obj.info.get('cik', '')).zfill(10)
        sec_url = f"https://data.sec.gov/rss?cik={cik}&count=10" if cik != "0000000000" else None
    except: sec_url = None

    st_url = f"https://www.stocktitan.net/rss/news/{symbol}"
    site_query = " OR ".join([f"site:{d}" for d in MAPPING.keys() if d != "stocktitan.net"])
    
    g_query = f'({site_query}) ("{symbol}" OR "{company_name}") when:1m'
    g_url = f"https://news.google.com/rss/search?q={urllib.parse.quote(g_query)}&hl=en-US&gl=US&ceid=US:en"

    sources = [("SEC官网", sec_url), ("财经媒体", st_url), ("Google聚合", g_url)]

    for source_label, url in sources:
        if not url: continue
        try:
            resp = requests.get(url, headers=headers, timeout=15)
            if "sec.gov" in url:
                root = ET.fromstring(resp.content)
                ns = {'atom': 'http://www.w3.org/2005/Atom'}
                for entry in root.findall('atom:entry', ns):
                    title = entry.find('atom:title', ns).text
                    link = entry.find('atom:link', ns).attrib.get('href')
                    acc_node = entry.find('.//{*}acceptance-date-time')
                    dt_utc = datetime.fromisoformat(acc_node.text.replace('Z', '+00:00')) if acc_node is not None else datetime.now(timezone.utc)
                    
                    if dt_utc < one_month_ago: continue
                    
                    if any(k in title.upper() for k in ["FDA", "APPROVE", "APPROVAL"]):
                        found_news.append({"ts_utc": dt_utc, "link": link})
            else:
                feed = feedparser.parse(io.BytesIO(resp.content))
                for entry in feed.entries:
                    pub_ts = datetime(*entry.published_parsed[:6], tzinfo=timezone.utc)
                    
                    if pub_ts < start_dt or pub_ts < one_month_ago: continue
                    
                    if "FDA" in entry.title.upper() and ("APPROVE" in entry.title.upper() or "APPROVAL" in entry.title.upper()):
                        found_news.append({"ts_utc": pub_ts, "link": entry.link})
        except: continue

    if found_news:
        found_news.sort(key=lambda x: x['ts_utc'])
        first_link = found_news[0]['link']
        return f'已官宣 (<a href="{first_link}">点击查看新闻</a>)'
    else:
        return "暂未找到官宣信息"

def send_tg_message(text):
    if not TG_TOKEN or not TG_CHAT_ID or not text:
        raise RuntimeError("Telegram配置缺失或消息为空")

    target_ids = [
        chat_id.strip()
        for chat_id in TG_CHAT_ID.split(',')
        if chat_id.strip()
    ]

    url = f"https://api.telegram.org/bot{TG_TOKEN}/sendMessage"
    failed_ids = []

    for chat_id in target_ids:
        try:
            response = requests.post(url, json={
                "chat_id": chat_id,
                "text": text,
                "parse_mode": "HTML",
                "disable_web_page_preview": True
            }, timeout=10)

            response.raise_for_status()

            result = response.json()
            if not result.get("ok"):
                failed_ids.append(chat_id)
                print(f"⚠️ Telegram发送失败，Chat ID: {chat_id}")

        except Exception as e:
            failed_ids.append(chat_id)
            print(f"⚠️ Telegram发送异常，Chat ID: {chat_id}: {type(e).__name__}: {e}")

    if failed_ids:
        raise RuntimeError(
            f"Telegram发送失败，涉及 {len(failed_ids)} 个Chat ID"
        )

    print(f"✅ Telegram发送成功，共发送至 {len(target_ids)} 个Chat ID")

def main():
    today_str = datetime.now().strftime("%Y-%m-%d")
    if os.path.exists(LAST_SUCCESS_FILE):
        with open(LAST_SUCCESS_FILE, "r") as f:
            if f.read().strip() == today_str:
                print(f"📌 今日 ({today_str}) 已成功推送，跳过。")
                return

    fda_url = "https://www.accessdata.fda.gov/scripts/cder/daf/index.cfm?event=report.page"
    headers = {'User-Agent': 'Mozilla/5.0'}
    
    # 读取历史记录（现在存储的是 unique_id，格式如 215866_SUPPL-45）
    if os.path.exists(ID_FILE):
        with open(ID_FILE, "r") as f:
            old_ids = set(f.read().splitlines())
    else:
        old_ids = set()

    try:
        response = requests.get(fda_url, headers=headers, timeout=30)
        response.raise_for_status()
        
        soup = BeautifulSoup(response.text, 'html.parser')
        tab_panel = soup.find('div', id='example2-tab2')
        
        if not tab_panel:
            raise RuntimeError("FDA页面未找到 example2-tab2，可能是页面结构变化或访问异常")

        date_headers = tab_panel.find_all('h4')
        records_to_send = []
        current_all_ids = list(old_ids)
        processed_this_run = set()  # 单次运行防重集合

        for header in date_headers:
            table = header.find_next('table')
            if not table:
                continue
        
            tbody = table.find('tbody')
            if not tbody:
                print("⚠️ FDA列表表格缺少tbody，跳过该表格")
                continue
        
            for row in tbody.find_all('tr'):
                cols = row.find_all('td')
                if len(cols) < 6: continue
                
                # 1. 提取 Submission 和 Classification
                sub_raw = cols[3].get_text(strip=True)
                sub_text = sub_raw.upper()    # 对应 Submission (如 SUPPL-45)
                class_text = cols[5].get_text().upper()  # 对应 Submission Classification
                
                # 2. 定义命中条件
                is_orig = "ORIG-1" in sub_text
                is_efficacy = "EFFICACY" in class_text
                
                if not (is_orig or is_efficacy):
                    continue

                note_suffix = " (Efficacy更新)" if is_efficacy else ""

                full_drug_text = cols[0].get_text(separator="\n", strip=True)
                drug_name_only = full_drug_text.split('\n')[0].strip()
                company = cols[4].get_text(strip=True)
                
                link_tag = cols[0].find('a')
                if link_tag and 'href' in link_tag.attrs:
                    match = re.search(r'ApplNo=(\d+)', link_tag['href'])
                    if match:
                        appl_no = match.group(1)
                        # 【核心修改】：组合成唯一的唯一键 (ApplNo + Submission)
                        unique_id = f"{appl_no}_{sub_raw}"
                        
                        # 如果本轮已经处理过该 specific 申请，或者历史记录中已经存在，则跳过
                        if unique_id in processed_this_run:
                            continue
                            
                        if unique_id not in old_ids:
                            # 深度核查
                            action_date = get_detailed_action_date(appl_no)
                            if not action_date: continue
                            
                            stock = get_verified_stock_data(company)
                            if stock:
                                if len(stock['ticker']) > 4:
                                    print(f"⏩ Ticker {stock['ticker']} 长度为 {len(stock['ticker'])}，超过4个字母，已跳过。")
                                    continue
                                announcement_status = investigate_first_announcement(stock['ticker'], stock['name'], action_date)
                                
                                records_to_send.append({
                                    "date": convert_date_to_chinese(action_date) + note_suffix,
                                    "ticker": stock['ticker'],
                                    "company": company,
                                    "drug": drug_name_only,
                                    "cap": stock['market_cap'],
                                    "price": stock['price'],
                                    "status": announcement_status,
                                    "link": f"https://www.accessdata.fda.gov/scripts/cder/daf/index.cfm?event=overview.process&ApplNo={appl_no}"
                                })
                                
                                processed_this_run.add(unique_id)
                                current_all_ids.append(unique_id)
                                time.sleep(1)

        if records_to_send:
            final_msg = f"<b>🧬 FDA新药获批更新 ({len(records_to_send)}家上市企业)</b>\n\n"
            msg_blocks = []
            for idx, item in enumerate(records_to_send, 1):
                block = (f"{idx}. 📅日期: {item['date']}\n"
                         f"    🏢公司: ${item['ticker']} ({item['company']})\n"
                         f"    💊药品: {item['drug']}\n"
                         f"    💰市值: ${item['cap']:.2f}B\n"
                         f"    💵股价: ${item['price']:.2f}\n"
                         f"    📢状态: {item['status']}\n"
                         f'    🔗<a href="{item["link"]}">点击查看FDA公告</a>')
                msg_blocks.append(block)
            
            final_msg += "\n\n".join(msg_blocks) + "\n\n#FDA #DrugApproval"
            send_tg_message(final_msg)

            with open(LAST_SUCCESS_FILE, "w") as f: f.write(today_str)
            with open(ID_FILE, "w") as f: f.write("\n".join(current_all_ids[-300:])) # 适当扩大保存容量
        else:
            print("💡 本次扫描没有发现符合条件的新获批。")

    except Exception as e:
        print(f"🛑 运行异常: {type(e).__name__}: {e}")
        raise

if __name__ == "__main__":
    main()
