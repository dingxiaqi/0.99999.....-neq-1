# 0.99999.....≠1

**可停止十进制的逐拍不等式与精确补足** · **A stoppable decimal and its exact complement**

题名中的点表示可以继续生成的动态数。按通常的实数定义，$0.\overline{9}=1$。本项目证明每次停止时读数严格小于 1，独立生成的末位单位恰好补足差额。

The dots in the title denote an ongoing process. Each stopped value lies strictly below one. A separately generated unit in its last place fills the gap exactly. The ordinary real limit is one.

[中文论文 · PDF](paper/zh.pdf) · [Paper in English · PDF](paper/en.pdf) · [主证明 · Lean](Hyper/Nines.lean) · [从数字串复核 · Raw digits](Checks/ReadoutAudit.lean) · [审核说明 · Review](REVIEW.md)

## 两个数如何生成？ / How do the digits arise?

| 停止时刻 / Tick | 连续 9 / Nines | 末位单位 / Unit | 同拍和 / Sum |
| ---: | ---: | ---: | ---: |
| 0 | 0.9 | 0.1 | 1.0 |
| 2 | 0.999 | 0.001 | 1.000 |
| 4 | 0.99999 | 0.00001 | 1.00000 |

每次从头运行 $n$ 拍，两路分别写 $n$ 个 9 和 $n$ 个 0。停止时，第一路补 9，第二路补 1。我们从这些数字串出发，在 Lean 中证明

$$
N_n < 1,\quad E_n = 10^{-(n+1)} > 0,\quad N_n+E_n=1,\quad
N_i+E_j=1\iff i=j.
$$

Each fresh run emits $n$ nines or $n$ zeros before the stop. At the stop, append a 9 or a 1 respectively. The numerical result is a constant function, while the stopped frame retains its width. Pairing 0.999 with 0.0001 instead gives 0.9991. The position of the last digit matters.

- **逐拍 / Pointwise** — The functions $N$ and $\mathbf{1}$ differ at every tick. The unique numerical correction is $E$.
- **超实数 / Hyperreals** — In Mathlib’s ultrapower, $[N]<1$ and $[E]$ is a positive infinitesimal with $[N]+[E]=1$.
- **实数 / Reals** — $\lim N_n=1$ and $\lim E_n=0$. The terminal 1 is a stop instruction. An ordinary infinite decimal has no digit after all natural-numbered places.

## 证明入口 / Proof guide

Read [DNT.Nines.title](Hyper/Nines.lean) for the joint statement and [ReadoutAudit.title_from_digits](Checks/ReadoutAudit.lean) for a formulation starting with digit lists. The three most important definitions are [nines and digit](Hyper/ClassicalChecks.lean), [the stopped digit word](Hyper/StopTail.lean), and [the machine readout](Hyper/Unified.lean).

| 论文 / Paper | Lean declarations in `DNT.Nines` |
| --- | --- |
| 1 · 唯一补足 / Unique correction | `strict`, `dynamic`, `complement`, `unique_correction` |
| 2 · 前缀与停止 / Frames | `prefixes`, `suffixes`, `frames`, `state`, `readings` |
| 3 · 对齐与最优界 / Alignment and sharp bounds | `alignment`, `clocks`, `early`, `late`, `sharp` |
| 4 · 超实数与实极限 / Hyperreals and limits | `real_limits`, `lift_readings`, `hyper_sum`, `hyper_result` |
| 5 · 任意选拍 / Resampling | `hyper_clocks`, `first_exception`, `late_limit`, `hyper_late_ne` |

## 复现 / Rebuild

安装 Git、Python 3.10 或更高版本和 Lean 工具链管理器 elan。在仓库根目录执行以下命令。Windows 可用 `py -3.12 -B audit.py`。首次运行需要联网获取依赖，保留仓库中的锁文件。

Install Git, Python 3.10 or later and elan. Run from the repository root with the supplied lock file. The first run needs network access for the toolchain, dependencies and Mathlib cache.

```sh
elan toolchain install leanprover/lean4:v4.12.0
lake exe cache get Mathlib/Data/Real/Hyperreal.lean
python3 -B audit.py
lake build Hyper
lake env lean Checks/ReadoutAudit.lean
```

The audit verifies the [proof source checksums](SHA256SUMS), the eight Git dependency revisions and the Lean version. It compiles the library and supplementary checks in a fresh output directory. The accepted axiom list consists of `propext`, `Classical.choice` and `Quot.sound`. Expected last line for this version of [audit.py](audit.py) is

```text
PASS: 204 theorem reports checked (197 library + 7 supplementary).
```

For an existing Mathlib build with dependencies under its own `.lake/packages`, the optional `--mathlib /path/to/mathlib4 --lean /path/to/lean` mode skips Git revision checks. The release audit uses the default mode. [Verification log](verification.txt)

The editable [中文源稿](paper/zh.typ) and [English source](paper/en.typ) use Typst 0.15.2. From the paper directory run `typst compile zh.typ` and `typst compile en.typ`. The supplied vector figure can be regenerated with `python3 stops.py` and ReportLab 4.5.1. Fonts include Libertinus Serif, Georgia, Arial, Consolas, Microsoft YaHei and SimSun. Font availability can change pagination.

## 研究范围 / Scope and credits

基于 [可停止十进制生成器 v0.1.0](https://github.com/dingxiaqi/stoppable-decimals-lean/tree/v0.1.0) 的独立论文。超实数解释已有先例，见两版论文第 5 页。研究问题与生成构想来自项目发起人。OpenAI Codex 和 AI 助手参与证明、撰写、翻译及审核。此为公开研究预印本，未经人工同行评审。

This paper builds on the project’s stoppable decimal generators. The hyperreal interpretation has precedents, cited on page 5. The project initiator supplied the question and generation model. OpenAI Codex and AI agents contributed to the proofs, prose, translation and review. This research preprint has not undergone human peer review.
