# Whale Dashboard — Claude Code Project Guide

Single-page JS dashboard for the Whale Intelligence options system. Deployed on
GitHub Pages. This repo is the VIEW; the scanner repo is the source of truth.

## Primary file
- **`index.html`** — the entire dashboard (HTML + inline CSS + inline JS).

## How it works
- Reads `results.json` from the scanner repo (`eastbiz/whale-intelligence`) via
  `raw.githubusercontent.com` to bypass GitHub Pages CDN caching.
- Renders opportunities and position actions by filtering on each item's `mode`
  (CSP / CC / LEAPS / CONVEXITY / BCS / SPIKE_CC / DROP_CSP) and `action`
  (BIG MOVE / TAKE PROFIT / EARNINGS WARNING / HOLD).
- **The scanner is authoritative.** This dashboard only displays what the
  scanner emits. Do not compute trading logic here — if a value is wrong, the
  fix is almost always in `whale_scanner.py`, not here.

## Key tabs / sections
- **Market = the home page (A140, 2026-12-23, John approved a mockup
  first).** `renderMarket()`; every class and helper is `hm`-prefixed, so
  nothing there can change another tab. Order = how often John reads it:
  **Actionable Today** (full width, one row per at-target name per
  strategy: stock + thumb, target gap, star contract, premium as % a year
  (A143: John does not decide on dollars per contract — not shown in the
  Premium column; the "room for N more = $X" total in "Already open" stays,
  his choice),
  buy-at / sell-at, the "vs your best deal" marks, what is already open),
  **Close Candidates** (every TAKE PROFIT / BIG MOVE / P&L SWING row; with
  fewer than 3, the open options nearest take-profit), **CSP positions**
  and **CC positions** (the same nine columns, a Total row, an in-loss
  line), and one small card for VIX / S&P 500 / Positions. Rules:
  - The count is `isGreenRow()` (AT only, A119) — the same predicate as
    the "At target" filter that `gotoActionable()` turns on.
  - The row shows the card's own facts: `hmStar()` (the `is_rec` row),
    `openTiming()` (the card's thumb rule), `earnExpiryBadge()`,
    `cc_capacity` / `assigned_cc`. Do not write a second rule for any of
    them here.
  - `position_actions` holds LEAPS_CALL rows: lists go through
    `hmShorts()`.
  - P&L sums live chain prices only, `isChainMark()`; the Total rows and
    the Actions page total row (`actionsTotalRow()`) must stay equal.
  - A sub-line may wrap between two facts (`hmFacts()`), never inside one;
    the tables scroll sideways inside their box on a narrow screen.
  - Near-target chips = `price_watch` `APPROACHING` (the yellow Price Watch
    tiles); `gotoNearTarget()` opens Opportunities with At / Near on.
- **Schwab banner (A141, 2026-12-23).** One bar above the header on every
  tab, red or amber, text from `schwabHealth()`. `renderAll()` attaches it
  to `.app` — a class; the page has no element with id "app", which is why
  the banner never showed before. "The scan is old" is `scanOverdue()`: no
  scan from the last scan day (today after 8:00 AM PT on a weekday, else
  the weekday before) — never a plain count of hours, which is true every
  weekend. The header badge uses the same rule since A142: "Scan overdue"
  or the state at the last scan — never "token may have expired" from the
  age alone. Both read one `overdue` value inside `schwabHealth()`.
  **A147 (2026-12-28):** a scan that Schwab's token rejection stops writes
  no new file; the scanner adds `failed_scan` to the file of the last good
  scan. `tokenRejectedScan()` reads it while it is later than the scan on
  the page: red badge and red banner, before the "scan overdue" state,
  Schwab's reply on hover (`bannerTip`). Before it the page read "Schwab
  live · token ok" from the last good scan.
- **Opportunities** — CSP, CC, LEAPS, Convexity, Bull Call Spread, Spike CC,
  Post-Drop filters. LEAPS and Convexity have sortable table views.
- **Positions** — current holdings. Positions-table rows are one block per
  ticker (2026-11-05, John: LEAPS lists read as belonging to the wrong
  stock): cells top-aligned, 2px divider between tickers, alternating row
  shade, no divider under a cell's last LEAPS line — keep the row divider
  STRONGER than the dividers inside the LEAPS cell.
  `Positions | Holdings | Trade History`
  switch on the right; the account buttons on the left apply to all three.
  **Holdings sort (2026-11-24, John):** Symbol, LEAPS $, CSP oblig. and
  Total exposure headers sort on click (`holdSort()` / `holdSortCmp()`);
  default Total exposure, largest first; a money column sorts largest
  first on the first click, Symbol A to Z; ties go to Total exposure, then
  symbol. The sort stays when the account filter changes; not saved
  across page loads.
  **Trade History (A73, 2026-09-15):** renders `results.trade_history` —
  closed option cycles from broker fills (stock price at the opening and
  closing fill, credit, buy-back, how closed, days held, kept % of credit,
  planned vs realized %/yr, DTE at open next to days actually held) plus open
  lots with their per-fill entry price. Newest first; filters for account
  (shared buttons), type (CC / CSP) and symbol (buttons built from the data,
  with counts) — John reads it per name before writing the next call.
  **LEAPS (A76, 2026-09-16):** a fourth type button. `renderLeapsHistory()`
  shows the `LONG_CALL` lots grouped by symbol — a summary line per name
  (contracts, cost, breakeven min–max and contract-weighted, stock now vs
  weighted BE, value, P&L) and one chip per EXPIRATION (DTE, contracts ×
  strikes, avg cost, BE range) — then one row per fill: stock at the buy,
  cost with the intrinsic + time-value split, breakeven and how far the
  stock had to rise, stock now vs breakeven, mark, P&L. Every number is the
  scanner's (`breakeven`, `extrinsic_*`, `mark`, `pnl_*`, `spot_vs_be_pct`;
  group lines from `trade_history.leaps_by_ticker` when all accounts are
  shown, plain sums of the same lot numbers under an account filter).
  `mark == null` prints "not priced" — the contract was not in that scan's
  position feed. "All" is CC + CSP only (`histTypeMatch`); long calls no
  longer print their cost in the Credit column. The symbol buttons follow
  the selected type. Closed-LEAPS %/yr is blank under 30 days held.
  **A76b:** lots with `src` set came from the position feed, not fills —
  `histSrcTag()` prints "IBKR lot" (Flex lot row: own cost + date) or
  "position avg" (aggregated row: average cost, newest lot date); the note
  line counts them and says closed IBKR LEAPS are not available yet.
  **A76c (John, 2026-09-17):** the per-symbol summary sits BELOW the
  symbol's rows as a subtotal row aligned to the columns (`leapsGroupFooter`:
  contracts, avg cost + total $, weighted BE with min–max, stock now, vs BE,
  market value, P&L) plus one thin "By expiration" chip line. A summary row
  ABOVE the group broke the column alignment for him — do not move it back.
  Every figure is the scanner's (credit/strike basis, calendar days);
  `renderTradeHistory()` only formats. The note line shows each feed's
  status — "0 Trade rows" on IBKR means the Flex query lacks the Trades
  section, not that IBKR had no trades. CSP/CC opportunity cards carry one
  line from the same data (`lastCycleLine()`): the last closed cycle of the
  same kind on that name.
- **CSP / CC Actions** — position exit alerts. BIG MOVE sorts to the top
  ("🔴 ACT NOW" section). Shows "⚠ price stale — check live" when the scanner
  flags an unreliable option mark (`mark_src` not `chain`/`chain_near`).

## Conventions
- Validate JS before delivering: extract inline `<script>` to a temp file and
  run `node --check`.
- No browser storage APIs beyond what already exists; keep changes minimal.
- LEAPS "vs Owned" compares raw breakeven with a DTE-mismatch flag (⚠ ±Nmo DTE)
  when expiries differ >90 days — intentional, keep it.
- **LEAPS expiration filter (2026-09-01, John's request; MULTI-select since
  2026-09-16):** buttons in `#leaps-expiry-filter` (All dates / one per
  distinct opportunity expiry, with "own Nx" showing his contracts at that
  date). Each date button TOGGLES membership in `leapsExpirySel` (array of
  8-digit keys, empty = all; persisted in localStorage). **Dec 2028 + Jan 2028
  start selected by default** (`LEAPS_EXPIRY_DEFAULT_MONTHS`) — John's
  preferred dates; Jan 2029 is one click. His own clicks override the default
  and persist. Selected dates filter rows (table AND cards) and scope vs Owned
  to owned LEAPS with the SAME expiration AS EACH ROW — no same-date position
  means NO comparison ("—"), by design; do not fall back to another date.
  "All dates" (selection empty) keeps the cross-expiry compare + DTE flag
  above. The home page's Actionable Today LEAPS click-through clears the selection
  for the session so its count maps 1:1 onto cards (A59). Expiry formats
  differ by source (opportunities `2028-01-21`, owned positions `20280121`) —
  always compare via `expKey()`, never raw strings.
- **★ Best only — the daily quick view (John, 2026-09-16, default ON):**
  `leapsBestOnly` (persisted) collapses the LEAPS view to ONE row per name —
  the scanner's ★REC contract, chosen across ALL expiries on extrinsic value.
  While on, the expiration buttons are hidden and the date selection is
  ignored (a pinned month could hide the best contract and show a worse one —
  the whole point of the toggle), and vs-Owned compares against the best
  owned position on ANY date via `leapsSameDateScope()`. Names with no
  published `is_recommended` row (MELI/MU/FIX on 2026-09-16) fall back to
  their cheapest-extrinsic row, longer DTE on a tie — a name must never
  disappear from the quick view. Toggle off = the full band × expiry explore
  view with the multi-select date filter.
- **LEAPS view defaults to At/Near buy target only (John, 2026-09-16):**
  `leapsNearOnly` (default true, persisted) filters the LEAPS table/cards to
  `in_zone === true` — the same predicate as the global 🎯 filter, keep them
  identical. The `#leaps-near-toggle` button shows the full list. The expiry
  buttons and the "No LEAPS card" panel are built from the FULL list, before
  this filter — a row hidden by the toggle is not a missing card.
- **The "No LEAPS card for N names" panel starts COLLAPSED and stays the way
  John left it** (`window.leapsMissingOpen`, via `ontoggle`). It used to
  re-expand on every date-filter click; John reads it only when
  troubleshooting. Do not re-add auto-open — the summary line already names
  the at/near count.

## Full context
The complete system guide, trading philosophy, gotchas, and conventions live in
the scanner repo's `CLAUDE.md` (`eastbiz/whale-intelligence`). Read that for
anything beyond dashboard rendering.

## Deploy
Push `index.html`; changes are live on GitHub Pages after the next scan writes
fresh `results.json`.

## CSP card layout (A91b, 2026-10-05, John)
- CSP and Post-Drop views are 2-up on wide screens (`#opps-grid.ladder2`);
  other views stay 3-up. Grid columns are `minmax(0,1fr)` so a wide ladder
  table scrolls inside its card and never pushes the page sideways.
- **The card tables have no IV column (A144, 2026-12-23).** John picks
  strike and expiry on the % a year and mixed the two % columns on a quick
  look. The IV is on hover of each row (`ladderRowTip()`; the star row
  shows the scanner's reason — plain words since A145 — and then its own
  IV; a reason written before A145 has the figures in it and gets nothing
  added). Do not bring the column back. The yearly
  column is `Prem %/yr` (`PREM_YR_TH`), the card's large figure reads
  "premium a year", the home page "Premium … a year" — one name for one
  figure. The bare word "Premium" means dollars. `$/ctr` stays.
- A card with a `csp_ladder` has NO Strike/DTE/Delta/Premium/$-day/
  Breakeven block (`_ladderCard`) — the ★ row carries the same numbers.
- Ladder columns: DTE, Expiry, Strike, Prem, $/ctr, Ann, δ, Entry. The Yield
  column and the "x% yield/30d" text are gone (yield/30d gates nothing since
  scanner A91; John counts dollars per contract, P43).
- The ★ / † / E / ⚠ / Entry legend prints ONCE above the grid
  (`#csp-legend`), not per card. The per-card ★ reason line stays.

## Text colours (A149, 2026-12-28, John: "Can you make them darker")
- **Three text grays only: `#111827` (main text), `#1f2937` (labels, table
  headers, tabs), `#374151` (the lightest: notes, units, neutral figures,
  the HOLD badge).** No lighter gray for TEXT. `#6b7280`, `#4b5563`,
  `#9ca3af`, `#d1d5db` are for borders and backgrounds only.
- Second request for the same thing. The first sweep (2026-10-05, "light
  gray text is hard to read") stopped at `#6b7280` / `#4b5563`; later work
  (the A140 home page and others) added more `#6b7280` text and one
  `#9ca3af`. The A149 sweep moved every text gray one step darker:
  `#374151` → `#111827`, `#4b5563` → `#1f2937`, `#6b7280` → `#374151`,
  `.hm-dim` `#9ca3af` → `#374151`. The colour helpers in the script that
  return a neutral text colour moved with them.
- Check after any dashboard change (must print 3: two borders and the
  HOLD card's left edge):
  ```
  grep -c -i "#6b7280\|#4b5563\|#9ca3af" index.html
  ```
- Measured on 20 views with the 2026-12-28 11:55 PT scan: the lightest
  gray text was 4.0-4.8 : 1 against its background before, 8.4-10.3 : 1
  after; text under 7 : 1 went from 40.0% of all characters to 22.3%.
  What is left under 7 : 1 is COLOURED text (green, orange, red, purple,
  blue), not gray. Not changed (asked 2026-12-28, John: "Not now"; do
  not change it until he asks). Lowest: orange
  `#d97706` figures 3.05 : 1, bright green `#16a34a` on a green tile
  3.00 : 1, `#ca8a04` on a yellow tile 2.74 : 1.
- The active tab is bold (`.tab.active{font-weight:700}`): with dark
  inactive tabs, colour alone no longer showed which tab is open.
- Sign colours did not change (green / red / orange, scanner guide A113).

## IBKR trades from the trade e-mails (A150, 2026-12-29, John: "Go live")
The IBKR statement ends at the prior close. Since A150 the scanner changes
its IBKR OPTION rows by the IBKR trade e-mails sent after the statement, so
a put John closed this morning is no longer a TAKE PROFIT row (EX-95). The
page shows what the scanner did; it computes nothing. Data:
`results.json` → `ibkr_email_feed` (`live`, `statement_to`,
`pending.changes`, `pending.waiting`, `mismatch`, `stale`, `note`) and
`email` on a changed `position_actions` / `exposure.call_spreads` row.
- `mailFeed()` returns the feed only when `live === true`. Every list below
  is empty with an older `results.json`.
- **Home page, Close Candidates box:** "Closed at IBKR · from the trade
  e-mail" — one line per short option closed after the statement
  (`mailClosed(true)`): contract, count, day and price, and the result. A
  closed option is no longer a row, so without this list it would vanish
  with no trace.
- **Actions page:** the blue note above the cards (`mailNoteHtml()`, box
  `act-mail-note`) lists every changed contract, long calls included, the
  e-mails that wait, and the mismatch line. It follows the account filter
  (shown for All and IBKR).
- **`mailTag(row)`** = the "✉ unconfirmed" mark, the scanner's sentence on
  hover. On the Actions cards, both position tables, the spread card and
  (glyph only) a Close Candidates row.
- **Warnings.** `mailMismatchText()`: the newest statement against the
  e-mails of its own day — amber, in the Close Candidates box and the
  Actions note. `mailFeedWarning()`: the e-mail file is old or the scan
  did not use it — its own amber bar under the Schwab bar
  (`ibkr-mail-banner`), on every tab, because the page is then a day behind
  for IBKR options.
- A result is "before fees" (the e-mail has no commission) and exists only
  for a position closed in full. Do not compute one on the page for a
  partial close: IBKR closes one lot and the e-mail does not say which.
- Dates come from the parts (`mailYmd()`, `mailExp()`), never
  `new Date('YYYY-MM-DD')` (A64).
- **Between two scans (A151, 2026-12-29, John: "Build republish job").** A
  job in the scanner repository (`ibkr_email_republish.py`) pushes a new
  `results.enc.json` when a new IBKR trade e-mail arrives: the LAST SCAN's
  file with the IBKR option rows changed by the e-mails. `scan_time` is
  still the scan's; `ibkr_email_feed.republish` = `{time, scan_time}`.
  - `mailRepublish()` returns that block while its `scan_time` is the
    page's. The header then reads "Scanned: … · ✉ IBKR trades 12:50 PT"
    (`loadData()`; the full sentence on hover), and the Actions note adds
    "Added at 12:50 PT; prices are from the 12:05 PT scan."
  - **Every price on such a page is the last scan's.** Do not show the
    republish time as the scan time, and do not use it in `scanOverdue()`
    or the Schwab badge — those are about the scan.
  - A short option opened after the scan has `mark_src` "email_fill"
    (`isMailFill()`): mark = the fill price ("your fill"), no P&L figure
    ("new · next scan" on the Actions table, "new — priced at next scan" on
    a card). It is not a chain mark, so the home page tables print "not
    priced" and no total counts it. Never print "price stale" for it: the
    price is not old, there is none yet.
  - The page has no auto-refresh: John reloads it (or presses Refresh).

## Logo = home, and the browser Back button (2026-12-30, John)

- The logo "Whale Intelligence" is a link to the home page: `goHome()` clicks
  the Market tab's own button and scrolls to the top.
- The browser Back / Forward buttons move between the tabs. `showTab()` adds
  one history entry per tab CHANGE (`history.pushState`, state only — the
  address does not change, so `?token=` stays). `popstate` clicks the tab's
  own button (`tabButton(name)`), so its render call runs as on a click.
  `tabButton()` finds a button by its `onclick="showTab('name'…"` text: a new
  tab must keep that form. Filters inside a tab are NOT history entries.
