"""Build the two original two-page research briefs with Python 3.12.

From problems/243, install requirements-pdf.txt in a virtual environment,
then run python build_brief.py. The font files are bundled with matplotlib.
"""

from pathlib import Path
from textwrap import dedent

from matplotlib import get_data_path, rcParams
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from pypdf import PdfReader
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

OUT = Path(__file__).resolve().parent / "output" / "pdf"
OUT.mkdir(parents=True, exist_ok=True)
W, H = A4
L, R = 47, W - 47
INK, TEAL, CLAY = "#162F3B", "#006B62", "#9E422B"
MUTED, RULE, PALE, WARM = "#475F69", "#BFD1CE", "#E9F4F0", "#F8EEE8"
FONT_DIR = Path(get_data_path()) / "fonts" / "ttf"
rcParams["mathtext.fontset"] = "stix"
PARSER = MathTextParser("path")
for alias, file in [
    ("Body", "DejaVuSans"), ("Bold", "DejaVuSans-Bold"), ("Book", "DejaVuSerif"),
    ("Mono", "DejaVuSansMono"),
]:
    pdfmetrics.registerFont(TTFont(alias, str(FONT_DIR / (file + ".ttf"))))


def width(s, font, pt):
    return pdfmetrics.stringWidth(s, font, pt)


def txt(x, y, s, font="Body", pt=10.4, color=INK, align="left"):
    d = width(s, font, pt)
    start = x - d * {"left": 0, "center": 0.5, "right": 1}[align]
    assert L - 1 <= start and start + d <= R + 1, (s, x, d)
    c.setFont(font, pt)
    c.setFillColor(HexColor(color))
    c.drawString(start, H - y, s)


def para(y, text, pt=10.4, leading=16, x=L, limit=R, color=INK):
    line = ""
    for word in dedent(text).split():
        if line and width(line + " " + word, "Body", pt) > limit - x:
            txt(x, y, line, pt=pt, color=color)
            line = ""
            y += leading
        line = (line + " " + word).lstrip()
    if line:
        txt(x, y, line, pt=pt, color=color)
    return y


def formula(y, latex, size=17.5, color=INK, center=W / 2):
    """Draw mathtext's glyphs in embedded vector fonts at the parsed positions."""
    eq = PARSER.parse("$" + latex + "$", dpi=72, prop=FontProperties(size=size))
    x0 = center - eq.width / 2
    y0 = H - y - eq.height / 2 + eq.depth
    assert x0 >= L and x0 + eq.width <= R, latex
    c.setFillColor(HexColor(color))
    for font, scale, codepoint, _glyph, x, v in eq.glyphs:
        alias = Path(font.fname).stem
        if alias not in pdfmetrics.getRegisteredFontNames():
            pdfmetrics.registerFont(TTFont(alias, font.fname))
        c.setFont(alias, scale)
        c.drawString(x0 + x, y0 + v, chr(codepoint))
    for x, v, w, h in eq.rects:
        c.rect(x0 + x, y0 + v, w, h, fill=1, stroke=0)


def line(x1, y1, x2, y2, color=RULE, thickness=0.7):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(thickness)
    c.line(x1, H - y1, x2, H - y2)


def box(x, y, w, h, color):
    c.setFillColor(HexColor(color))
    c.rect(x, H - y - h, w, h, fill=1, stroke=0)


def pick(es, en):
    return es if spanish else en


def head(page):
    box(L, 34, 4, 17, TEAL)
    txt(L + 13, 47, "ERDŐS   /   243", "Bold", 11.5, TEAL)
    txt(R, 46, pick("TEORÍA DE NÚMEROS     /     ES", "NUMBER THEORY     /     EN"),
        "Bold", 8.6, MUTED, "right")
    line(L, 64, R, 64)
    line(L, 788, R, 788)
    txt(L, 807, pick("Preparado con OpenAI Codex", "Prepared with OpenAI Codex"), "Body", 8.3, MUTED)
    txt(R, 807, f"LEAN 4.37.1      /      0{page}   -   02", "Bold", 8.3, TEAL, "right")


def section(y, number, s):
    txt(L, y, number, "Bold", 10, TEAL)
    txt(L + 29, y, s, "Bold", 13.2)


def link(left, y, label, url):
    txt(left, y, label, "Bold", 8.6, TEAL)
    x = left + width(label, "Bold", 8.6)
    line(left, y + 3, x, y + 3, TEAL, 0.45)
    c.linkURL(url, (left, H - y - 5, x, H - y + 10), relative=0, thickness=0)


def page_one():
    head(1)
    txt(L, 95, pick("RESULTADO PARCIAL    /    PROBLEMA ABIERTO",
                    "PARTIAL RESULT    /    OPEN PROBLEM"), "Bold", 9.2, CLAY)
    txt(L, 136, pick("Sumas de recíprocos", "Sums of reciprocals"), "Book", 29)
    y = para(168, pick(
        "Erdős pregunta si toda sucesión estrictamente creciente de enteros positivos "
        "que satisface estas dos condiciones acaba siguiendo la recurrencia de Sylvester.",
        "Erdős asks whether every strictly increasing sequence of positive integers "
        "satisfying the following two conditions must eventually follow the Sylvester recurrence."))
    assert y <= 185
    formula(222, r"\lim_{n\to\infty}\frac{a_{n+1}}{a_n^2}=1,"
                 r"\qquad \sum_{n\geq 0}\frac{1}{a_n}\in\mathbb{Q}", 18)
    box(L, 265, R - L, 170, PALE)
    box(L, 265, 3, 170, TEAL)
    txt(L + 18, 290, pick("CRITERIO VERIFICADO EN LEAN", "CRITERION VERIFIED IN LEAN"),
        "Bold", 9.4, TEAL)
    formula(314, r"P_n=\prod_{j<n}a_j,\qquad P_0=1,\qquad W_n=P_n/a_n.", 14.2)
    formula(360, r"a_{n+1}=a_n^2-a_n+1\qquad\Longleftrightarrow\qquad W_{n+1}-W_n\leq B",
            17.2, TEAL)
    y = para(395, pick(
        "Cada afirmación se exige desde algún índice. A la derecha basta que exista "
        "una constante real B. Los descensos pueden ser arbitrariamente grandes.",
        "Each statement is required from some index onward. On the right it suffices "
        "that a real constant B exists. Downward steps may be arbitrarily large."),
        10.1, 15, L + 18, R - 16)
    assert y < 425
    section(476, "01", pick("De la suma racional a los enteros", "From a rational sum to integers"))
    y = para(501, pick(
        "Si la suma vale p/q, con q positivo, multiplicamos cada cola por un denominador "
        "común del prefijo. Al restar el prefijo se obtiene un entero positivo.",
        "Write the sum as p/q with q positive. Multiply each tail by a common denominator "
        "of the prefix. Subtracting the prefix gives a positive integer."))
    assert y <= 518
    formula(552, r"D_n=qP_n,\quad D_{n+1}=a_n D_n,\quad C_n=D_n\sum_{j\geq n}\frac{1}{a_j},"
                 r"\quad C_{n+1}=a_n C_n-D_n.", 15.5)
    y = para(599, pick(
        "El primer sumando domina la cola. Por la hipótesis del límite, el cociente de "
        "dos numeradores consecutivos tiende a uno. La identidad siguiente permite "
        "trasladar la cota de los incrementos de W a los de C.",
        "Each tail is asymptotic to its first term, so the ratio of successive numerators "
        "tends to one by the ratio hypothesis. The following identity transfers an upper bound on the rises of W "
        "to the rises of C."))
    assert y <= 632
    formula(669, r"C_n=qW_n+\frac{C_{n+1}}{a_n}", 18, TEAL)
    y = para(714, pick(
        "El último término acaba decreciendo. En efecto, el numerador crece por un "
        "factor menor que dos y el denominador al menos se duplica. Podemos, por tanto, "
        "acotar cada subida posterior de C por un entero positivo H.",
        "The last term eventually decreases. Its numerator grows by a factor less than "
        "two and its denominator at least doubles. We may therefore bound every later "
        "rise of C by a positive integer H."))
    assert y < 769
    c.showPage()


def block_diagram():
    box(L, 298, R - L, 154, PALE)
    txt(L + 16, 320, pick("EJEMPLO    /    H = 3", "EXAMPLE    /    H = 3"), "Bold", 8.8, TEAL)
    xs = [W / 2 + i * 87 for i in range(-2, 3)]
    y = 380
    c.setStrokeColor(HexColor(TEAL))
    c.setLineWidth(1.3)
    c.bezier(xs[0], H - y, xs[0] + 37, H - 318, xs[-1] - 37, H - 318, xs[-1], H - y)
    line(xs[-1] - 10, y - 5, xs[-1], y, TEAL, 1.3)
    line(xs[-1] - 1, y - 11, xs[-1], y, TEAL, 1.3)
    txt(W / 2, 358, pick("salto mínimo   +4", "minimum rise   +4"), "Bold", 9.5, TEAL, "center")
    for i, x in enumerate(xs):
        blocked = 1 <= i <= 3
        box(x - 34, 388, 68, 26, WARM if blocked else TEAL)
        txt(x, 406, str(362 + i), "Bold", 12, CLAY if blocked else "#FFFFFF", "center")
        if blocked:
            txt(x, 431, ["", "11 × 33", "7 × 52", "5 × 73"][i], "Body", 9.7, CLAY, "center")


def page_two():
    head(2)
    section(102, "02", pick("Por qué C no puede tender a infinito", "Why C cannot tend to infinity"))
    y = para(129, pick(
        "Si dos numeradores consecutivos coinciden suficientemente tarde, la divisibilidad "
        "y el tamaño del salto siguiente fuerzan otra coincidencia. Repitiendo se obtiene "
        "la recurrencia. Si falla, los saltos son enteros no nulos y su tamaño relativo "
        "tiende a cero. Por tanto, los numeradores tienden a infinito.",
        "A sufficiently late equality of consecutive numerators forces another equality "
        "by divisibility and the size of the next jump. Iteration gives the recurrence. "
        "If it fails, the jumps are eventually nonzero integers of vanishing relative "
        "size, so the numerators tend to infinity."))
    y = para(y + 25, pick(
        "Todo divisor común de C y D persiste y divide alguna subida posterior, de modo "
        "que es a lo sumo H. Alcanzado el mayor divisor G, los multiplicadores posteriores "
        "son coprimos dos a dos. Si dos compartieran un factor d mayor que uno, tras el "
        "segundo ambos estados serían divisibles por dG.",
        "Every common divisor of C and D persists and divides a later rise, so it is "
        "at most H. Once the largest such divisor G is attained, later multipliers are "
        "pairwise coprime. If two shared a factor d greater than one, both states "
        "would be divisible by dG after the second."))
    assert y < 287, y
    block_diagram()
    y = para(480, pick(
        "Elegimos H multiplicadores posteriores mayores que H. Una vez que todos "
        "dividen a D, el teorema chino del resto da un bloque de H enteros consecutivos "
        "por encima de C, cada uno múltiplo de un multiplicador elegido. Ocupar uno de "
        "esos valores daría un divisor común mayor que H. Cruzarlos requiere una subida "
        "de al menos H + 1. Esto contradice la cota.",
        "Choose H later multipliers greater than H. Once they all divide D, the Chinese "
        "remainder theorem gives a block of H consecutive integers above C, each divisible "
        "by a chosen multiplier. Landing on any of them would give a common divisor greater "
        "than H. Passing over the block requires a rise of at least H + 1, contradicting "
        "the bound."))
    assert y <= 560
    y = para(y + 24, pick(
        "En sentido inverso, la recurrencia hace constante el cociente del producto "
        "anterior entre el término actual menos uno. Así W queda acotada.",
        "Conversely, the recurrence makes the ratio of the previous product to the "
        "current term minus one eventually constant. Hence W is bounded."))
    assert y < 616
    box(L, 624, R - L, 87, WARM)
    txt(L + 15, 646, pick("EL PASO PENDIENTE", "THE MISSING STEP"), "Bold", 9.4, CLAY)
    y = para(667, pick(
        "Sabemos que el cociente entre valores consecutivos de W tiende a uno. "
        "Hay que deducir una cota superior para sus diferencias usando la "
        "racionalidad de la suma. El límite por sí solo no da esa cota.",
        "We know the ratio of successive values of W tends to one. We still need "
        "to use rationality of the sum to obtain an upper bound on their differences. "
        "The ratio limit alone cannot give that bound."), 9.9, 15, L + 15, R - 13)
    assert y <= 700
    txt(L, 738, "Erdos243.sylvester_iff_bounded_rises", "Mono", 9.8)
    link(L, 764, pick("Enunciado", "Question"), "https://erdosproblemaday.com/problem/243")
    link(L + 104, 764, pick("Colas · Koizumi", "Tails · Koizumi"), "https://arxiv.org/abs/2504.05933")
    link(L + 232, 764, pick("Bloques · Cook, §7", "Blocks · Cook, §7"),
         "https://wcook04.github.io/practical-formal-verification/papers/"
         "erdos243-reciprocal-tail-reasoning-surface.pdf")
    c.showPage()


for spanish in [True, False]:
    path = OUT / pick("resumen.pdf", "brief.pdf")
    c = Canvas(str(path), pagesize=A4, invariant=1, pageCompression=1,
               lang=pick("es", "en"))
    c.setTitle("Erdős 243 | " + pick("Sumas de recíprocos", "Sums of reciprocals"))
    c.setAuthor("OpenAI Codex")
    page_one()
    page_two()
    c.save()
    doc = PdfReader(path)
    assert len(doc.pages) == 2
    assert "Erdos243.sylvester_iff_bounded_rises" in doc.pages[1].extract_text()
    assert len(doc.pages[1]["/Annots"]) == 3
    print(path)
