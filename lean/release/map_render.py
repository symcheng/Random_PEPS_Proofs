"""Render the verified entry index as a standalone, printable SVG."""
from datetime import date
from html import escape

from flagship.replay import VERSION

MAP_DATE = date(2026, 12, 18)


def overview(data, lines, zh=False):
    """Draw one reviewed reference per group and link every individual entry."""
    def tr(en, cn):
        return cn if zh else en

    groups = data["labels"]
    n_main = len(groups)
    n_entries = sum(len(g["entries"]) for g in groups)
    n_support = sum(len(g["entries"]) for g in data["support"])
    n_direct = sum(len(e["direct"]) for g in groups + data["support"] for e in g["entries"])
    n_cases = len(data["pars"])
    tables = data["tables"]
    integers = sum(int(t["rows"]) for t in tables)
    numbers = {g["key"]: f"{i:02d}" for i, g in enumerate(groups, 1)}
    title = tr("Main-text theorem dependencies", "正文定理依赖图")
    guide = tr("Open any mark to inspect its Lean entry. The tall mark identifies the example shown in that row.",
               "每格对应一个 Lean 入口。点击可查看陈述和证明路径，深色长格对应本行示例。")
    desc = tr(f"{n_main} theorem labels, {n_entries} main entries and {n_support} supporting results. ",
              f"{n_main} 条正文定理，{n_entries} 个正文入口，{n_support} 条辅助结论。") + guide
    width, top, row_h, extra_h = 1800, 234, 76, 82
    cert_y = top + n_main * row_h
    support_y = cert_y + 278
    sub_top = support_y + 166
    foot = sub_top + len(data["support"]) * extra_h
    height = foot + 168
    svg = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" lang="{tr("en", "zh-CN")}" '
           'role="group" aria-labelledby="title desc">',
           f'<title id="title">{escape(title)}</title><desc id="desc">{escape(desc)}</desc>',
           '<style>text{font-family:"Avenir Next","Segoe UI","PingFang SC","Noto Sans CJK SC",sans-serif}'
           '.mono{font-family:Menlo,Consolas,"DejaVu Sans Mono",monospace}'
           'a{cursor:pointer}a:hover .mark,a:focus .mark{fill:#112a42;stroke:#112a42;stroke-width:2}'
           'a:hover .root,a:focus .root{text-decoration:underline}</style>']
    navy, ink, muted = "#102d43", "#173649", "#475f70"
    teal, indigo = "#006d65", "#51458f"

    def rect(x, y, w, h, fill, r=0, cls=""):
        style = f' class="{cls}"' if cls else ""
        svg.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{fill}"{style}/>')

    def txt(x, y, content, size=18, color=ink, bold=400, cls="normal", anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" class="{cls}" fill="{color}" '
                   f'font-weight="{bold}" text-anchor="{anchor}">{escape(str(content))}</text>')

    def headings(y, supporting):
        rect(0, y, width, 52, "#efedf9" if supporting else "#e7eff3")
        cols = [(52, tr("PROOF FILE", "辅助证明文件") if supporting else tr("MANUSCRIPT", "论文定理")),
                (474, tr("RESULTS", "结论数") if supporting else tr("ENTRIES", "入口数")),
                (826, tr("SELECTED RESULT", "辅助结论示例") if supporting else tr("LEAN ENTRY", "Lean 入口示例")),
                (1290, tr("DIRECT REFERENCE", "直接引用示例") if supporting
                 else tr("DIRECT THEOREM REFERENCE", "直接引用的引理或定理"))]
        for x, label in cols:
            txt(x, y + 33, label, 17, indigo if supporting else navy, 700)

    def draw_row(index, y, line, supporting=False):
        row, dep, kind = line
        key, root = row["key"], row["sample"]
        count = len(row["entries"])
        accent = indigo if supporting else teal
        pale = "#b4aed5" if supporting else "#8cc7c2"
        face = "#f4f8fa" if index % 2 else "#fff"
        h = extra_h if supporting else row_h
        mid = y + h // 2
        # Keep the namespaces whenever the two short names would coincide.
        short_root, short_dep = root.split(".")[-1], dep.split(".")[-1]
        if short_root == short_dep:
            short_root, short_dep = (n.removeprefix("PEPSProofs.") for n in (root, dep))
        svg.append(f'<g data-key="{escape(key)}" data-count="{count}" data-kind="{kind}" '
                   f'data-reference="{escape(dep)}"><title>{escape(root)} → {escape(dep)}</title>')
        rect(0, y, width, h, face)
        ident = chr(65 + index) if supporting else numbers[key]
        rect(50, mid - 18, 40, 36, accent, 5)
        txt(70, mid + 6, ident, 18, "#fff", 700, "mono", "middle")
        txt(109, mid - 5, row["title"][int(zh)], 19, ink, 700)
        desc = key.removeprefix("support:") + ".lean" if supporting else key
        txt(109, mid + 19, desc, 16, muted, 400, "mono")
        txt(500, mid + 7, count, 21, accent, 700, "mono", "end")
        # The order of the marks matches the tables and the entry selector.
        for j, entry in enumerate(row["entries"]):
            name = entry["n"]
            x = 522 + 13 * j
            selected = name == root
            svg.append(f'<a href="DEPENDENCIES.html#{escape(key)}/{escape(name)}" '
                       f'aria-label="{escape(name)}"><title>{escape(name)}</title>')
            rect(x - 2, mid - 23, 13, 46, "transparent")
            r = 17 if selected else 10
            rect(x, mid - r, 9, 2 * r, accent if selected else pale, 2, "mark")
            if selected:
                rect(818, mid - 23, 389, 46, "transparent")
                txt(826, mid + 6, short_root, 18, ink, 600, "mono root")
            svg.append("</a>")
        svg.append(f'<path d="M1230 {mid}h32m-7 -6 7 6 -7 6" fill="none" '
                   f'stroke="{accent}" stroke-width="2.5" stroke-linecap="round"/>')
        txt(1290, mid - 4 if supporting else mid + 6, short_dep, 18, accent, 600, "mono")
        if supporting:
            txt(1290, mid + 20, tr("Theorem", "定理") if kind == "theorem" else tr("Constant", "常量"),
                16, muted)
        svg.append("</g>")

    rect(0, 0, width, height, "#fff")
    rect(0, 0, width, 182, navy)
    rect(0, 0, 10, 182, "#69d5bf")
    txt(52, 43, f"PEPS / LEAN 4    ·    v{VERSION}    ·    {MAP_DATE}", 19, "#86ddcc", 700)
    txt(50, 104, title, 45, "#fff", 700)
    txt(53, 148, guide, 18, "#d3e6ed")
    stats = [(1000, n_main, tr("Theorem labels", "正文定理")),
             (1196, n_entries, tr("Main entries", "正文入口")),
             (1370, n_support, tr("Supporting results", "辅助结论")),
             (1595, n_entries + n_support, tr("Audited entries", "核验入口总数"))]
    for x, value, caption in stats:
        txt(x, 94, value, 45, "#fff", 700)
        txt(x, 133, caption, 18, "#d3e6ed")
    headings(top - 52, False)
    for i, line in enumerate(lines[:n_main]):
        draw_row(i, top + i * row_h, line)

    # Separate the exact low-dimensional comparisons from the additional
    # checkerboard parameter checks. Their counts refer to different objects.
    rect(0, cert_y, width, 278, "#edf6f5")
    rect(875, cert_y + 32, 2, 214, "#bddad6")
    low, obs, checker = (numbers[key] for key in
                         ("fd:thm:lowcorner", "ext:thm:fullobservables", "ext:thm:checkerboardsixqubits"))
    txt(52, cert_y + 51, f"{low}    " + tr("Three low-dimensional pairs", "三组低维参数"), 25, teal, 700)
    txt(52, cert_y + 91, tr("Square tori with L ≥ 3. Lean’s kernel checks 665 exact comparisons.",
                            "定理适用于 L ≥ 3 的正方形环面。Lean 内核核验了 665 个精确比较。"), 19)
    txt(52, cert_y + 129, "(D, p)    (3, 2) × 509      (4, 2) × 78      (2, 3) × 78", 20, navy, 600, "mono")
    txt(52, cert_y + 187, f"{obs}    " + tr("Four simultaneous outputs", "四个局域量的联合估计"), 25, teal, 700)
    txt(52, cert_y + 228, tr("All p, D ≥ 2 except (2, 2), for L ≥ 3 and any fixed support bound m ≥ 1.",
                             "覆盖 p、D ≥ 2 且 (p, D) ≠ (2, 2)，适用于 L ≥ 3、任意固定支撑上界 m ≥ 1。"), 19)

    txt(920, cert_y + 51, f"{checker}    " + tr("Checkerboard sampling", "棋盘格采样"), 25, teal, 700)
    txt(920, cert_y + 91, tr(f"D ≥ 6, p ≥ 2, even L ≥ 4. The audit also checks {n_cases} pairs.",
                             f"全称定理覆盖 D ≥ 6、p ≥ 2、偶数 L ≥ 4。另核验 {n_cases} 组具体参数。"), 19)
    for i, (key, detail) in enumerate([
        ("D = 6, p = 2", tr(f"{len(tables)} star families with {integers:,} integer rows",
                            f"{len(tables)} 组星形证书，共 {integers:,} 行整数数据")),
        ("D = 7, p = 2", tr("Spin and block checks  ·  Polygon series bound 35118 / 10⁶",
                            "自旋与块比较，多边形级数上界 35118 / 10⁶")),
        ("ThroughEight", tr("D ≥ 8 at p = 2   ·   D ≥ 6 at p ≥ 3",
                            "p = 2 时 D ≥ 8    ·    p ≥ 3 时 D ≥ 6"))]):
        txt(920, cert_y + 139 + i * 41, key, 19, navy, 600, "mono")
        txt(1114, cert_y + 139 + i * 41, detail, 19)

    txt(52, support_y + 52, tr("Supporting proofs", "辅助证明"), 32, indigo, 700)
    txt(53, support_y + 88, tr(
        "Each result has its own reference paths. The examples show theorems or constants used directly in the statement or proof.",
        "辅助结论单独审计，不计入正文定理数。每行举出陈述或证明中直接引用的一个定理或常量。"), 19)
    txt(width - 54, support_y + 50, tr(f"{len(data['support'])} files    /    {n_support} results",
                                      f"{len(data['support'])} 个文件    /    {n_support} 条结论"),
        22, indigo, 700, anchor="end")
    headings(sub_top - 52, True)
    for i, line in enumerate(lines[n_main:]):
        draw_row(i, sub_top + i * extra_h, line, True)

    rect(0, foot, width, 168, navy)
    inv = data.get("inventory")
    if inv:
        m, d, th, priv = (f"{int(inv[k]):,}" for k in
                          ("modules", "declarations", "theorems", "private_theorems"))
        txt(52, foot + 39, tr(f"Project inventory    ·    {m} modules    /    {d} declarations    /    "
                              f"{th} theorems, including {priv} private theorems",
                              f"项目清单    ·    {m} 个模块    /    {d} 个声明    /    "
                              f"{th} 条定理，其中 {priv} 条为私有定理"), 21, "#86ddcc", 700)
    txt(53, foot + 76, tr(
        f"The {n_entries + n_support} entries have {n_direct:,} direct project references. Each arrow points to one example.",
        f"{n_entries + n_support} 个核验入口共记录 {n_direct:,} 条项目内直接引用。箭头从使用者指向被引用的声明，每行选取一个示例。"),
        18, "#fff", 600)
    txt(53, foot + 109, tr(
        "Theorem 01 assumes actual-prefix locality. Theorem 03 proves its local estimates under the Gaussian law.",
        "第 01 条保留实际前缀局部性假设。第 03 条在原始高斯分布下证明所需的局部估计。"), 18, "#d3e6ed")
    txt(53, foot + 141, tr(
        "Short names omit namespaces. Keep DEPENDENCIES.html beside this SVG to open full names, statements and paths.",
        "图中短名省略命名空间。将 DEPENDENCIES.html 与本图保存在同一目录，即可查看全名、陈述和路径。"), 18, "#d3e6ed")
    return "\n".join([*svg, "</svg>"]) + "\n"
