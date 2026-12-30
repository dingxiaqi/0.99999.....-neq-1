#let title = "0.99999.....≠1"
#let addr = "https://github.com/dingxiaqi/0.99999.....-neq-1"
#let ink = rgb("#172a3b")
#let cyan = rgb("#006962")
#let grey = rgb("#52677a")
#let rule = rgb("#b4c7ca")
#let wash = rgb("#edf6f4")
#let sans = ("Arial", "Microsoft YaHei")
#let mono = ("Consolas", "DejaVu Sans Mono")
#let ui(body, size: 9.2pt, color: grey, bold: false) = text(body,font: sans, size: size, fill: color, weight: if bold {"bold"} else {"regular"})
#let code(body) = text(body, font: mono, size: 9pt, fill: cyan)
#let outline(num, body) = block(above: 0pt, below: 14pt)[
  #ui(num,size: 15pt, color: cyan, bold: true)#h(9pt)#ui(body, size: 19pt, color: ink, bold: true)
]
#let section(body) = block(above: 19pt,below: 10pt)[#ui(body, size: 12pt, color: cyan, bold: true)]
#let notice(name, body) = block(width: 100%,fill: wash, stroke: (left: 2pt+cyan),inset: (x: 11pt,y:9pt),above:11pt,below:11pt)[
  #ui(name, size: 10pt, color: cyan, bold: true)#h(5pt)#body
]
#let verify(names) = {
  v(1fr)
  line(length:100%,stroke:0.45pt+rule)
  v(-2pt)
  link(addr + "/blob/v1.0.0/Hyper/Nines.lean")[#ui("LEAN 4",size:8pt, bold:true, color:cyan) #h(6pt)#code(names)]
}
#let numbertable(cols, ..cells) = {
  set text(size:10.8pt)
  set par(leading: 4pt)
  table(columns:cols,align:(left + horizon),inset:(x:7pt,y:8pt),stroke:none,
    fill:(x,y)=>if y==0 {wash} else {none},
    table.hline(stroke:0.7pt+cyan),..cells.pos(),table.hline(stroke:0.45pt+rule))
}
#let layout(lang, subtitle, doc) = {
  set document(title: title, author: "dingxiaqi", description: subtitle, date: none)
  set text(font: ("Libertinus Serif","SimSun"),lang:lang,size: if lang=="zh" {12pt} else {12.1pt}, fill: ink)
  set par(leading:if lang=="zh" {8.8pt} else {6pt},spacing:12pt,justify:true)
  set page(paper:"a4",margin:(x:22mm,top:23mm,bottom:23mm),
    header:context [
      #ui(if lang=="zh" {"动态数学    /    可停止十进制生成器"} else {"DYNAMIC MATHEMATICS    /    STOPPABLE DECIMALS"},bold:true,color:cyan,size:8pt)
      #h(1fr)#ui(if lang=="zh" {"研究论文    ·    中文版"} else {"RESEARCH PAPER    /    ENGLISH"},size:8pt)
      #v(-3pt)#line(length:100%,stroke:0.5pt+rule)
    ],
    footer:context [
      #ui("dingxiaqi     /     v1.0.0     /     2026-12-30",size:8pt)#h(1fr)#ui(title,size:9pt,color:cyan)#h(14pt)#ui(counter(page).display("1 / 1",both:true),bold:true,size:8pt)
    ])
  show math.equation.where(block:true): set block(above:11pt,below:11pt)
  show link: set text(fill:cyan)
  show raw: set text(font:mono, size:9.1pt,fill:cyan)
  block(below:14pt)[
    #text(title,font:"Georgia",weight:"bold",size:34pt,ligatures:false)
    #v(2pt)
    #ui(subtitle,size:12pt,color:cyan,bold:true)
  ]
  doc
}
