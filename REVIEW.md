# 发布前审核 / Pre-publication review

**0.99999.....≠1** · v1.0.0 · 2026-12-30

三位 AI 审稿助手在发布前分别核对数学语义、形式证明与复现、双语表述和引文。三方均未提出阻断发布的数学问题。以下是审核意见及处理记录。尚未经过人工同行评审。

Three AI reviewers examined the work before publication. Their reviews identified clarifications and no blocking mathematical error. Human peer review remains outstanding.

| Review | Findings and changes |
| --- | --- |
| 数学语义 / Mathematical semantics | Checked the independent word definitions, tick zero, the sign of the error, the sharp bounds, the widths and the ultrapower criterion. Both papers now explain why the one-exception example has real limit one. |
| 形式证明 / Formal verification | Distinguished inequality of two functions in `title` from pointwise strict inequality in `strict`. Kept the positive infinitesimal claim tied to the original sequence. The supplementary check decodes raw words and proves the limit in the exceptional case. |
| 双语与文献 / Language and sources | Checked five statements in each paper, numerical examples and three references. Both subtitles explicitly mention the real limit of one. The text identifies the sign bit and credits prior hyperreal interpretations. |

## 复现范围 / Scope

- The signed generator library was rebuilt with `lake build Hyper`. The project audit used Lean 4.12.0 in a separate directory, with the eight Git dependency revisions pinned by the Lake manifest. The final [audit](verification.txt) covers 197 library theorems and seven supplementary theorems.
- The 28 declarations of [DNT.Nines](Hyper/Nines.lean) belong to the 197. The seven [supplementary declarations](Checks/ReadoutAudit.lean) import the library and reuse its results. They check the connection to raw digits and are not logically independent foundations.
- The build reused compiled Mathlib dependencies on one Windows machine. The dependency sources were checked against their locked Git revisions. A rebuild of all dependencies from source on an unrelated machine remains untested.
- Lean checks the formal statements. It does not validate historical priority, natural-language interpretation, typography or the correctness of its own implementation. Neither the standard real identity nor the use of an ultrapower to retain a nonzero gap is claimed as a discovery here.
