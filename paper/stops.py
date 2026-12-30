"""Create the vector illustration with ReportLab. Run inside paper/."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

page = Canvas(str(Path(__file__).with_name("stops.pdf")), pagesize=(470, 94),
              invariant=1, pageCompression=1)
page.setTitle("Three simultaneous stops")
for index, n in enumerate((0, 2, 4)):
    x = 79 + 156 * index
    page.setFillColor(HexColor("#f3f6f7"))
    page.rect(x - 74, 0, 146, 94, stroke=0, fill=1)
    page.setFillColor(HexColor("#52677a"))
    page.setFont("Helvetica", 9)
    page.drawCentredString(x, 80, f"n = {n}")
    side = x + (n + 3) * 4.5
    page.setFillColor(HexColor("#cbe9e1"))
    page.rect(side - 10, 6, 11, 63, stroke=0, fill=1)
    page.setFillColor(HexColor("#172a3b"))
    page.setFont("Courier", 15)
    page.drawRightString(side, 56, "0." + "9" * (n + 1))
    page.drawRightString(side, 38, "+ 0." + "0" * n + "1")
    page.setStrokeColor(HexColor("#006962"))
    page.setLineWidth(0.8)
    page.line(side - 9 * (n + 5), 31, side + 3, 31)
    page.setFillColor(HexColor("#006962"))
    page.setFont("Courier-Bold", 15)
    page.drawRightString(side, 12, "1." + "0" * (n + 1))
page.save()
