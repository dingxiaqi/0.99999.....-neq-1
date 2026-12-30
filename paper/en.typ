#import "style.typ": *
#show: layout.with("en", "A stoppable decimal, its exact complement and its real limit of one")

#ui("ABSTRACT", color:cyan, bold:true, size:9pt) #h(4pt) How far is a growing string of nines from one? We generate two decimal words independently and prove from their digits that the second fills the gap exactly. It is positive at every finite stop and represents a positive infinitesimal in an ultrapower. We give sharp error bounds for misaligned stops and compare pointwise equality, ultrapower equality and real limits. Lean 4 checks the main results.

#notice("Title convention")[The dots denote a process that may continue. The usual real decimal $0.overline(9)$ equals 1. A subscript $D$ retains the entire function of stopped values, and $bold(1)$ is the constant function with value one.]
$ (0.999 dots.c)_D + (0.000 dots.c 1)_D = bold(1), quad (0.999 dots.c)_D != bold(1). $

#section[1　Two independent rules]
Start a fresh run for each $n in NN$, beginning at tick 0. The first generator writes a 9 on each of $n$ ticks and appends a 9 at the stop. The second writes a zero on each tick and appends a 1 at the stop. Both words have $n+1$ fractional digits. The 1 appears only on stopping. No ordinary decimal place follows all places indexed by natural numbers.
#align(center)[#image("stops.pdf",width:96%)]
#align(center)[#ui("Figure 1. The shaded column marks the common last place at three stops.",size:9pt)]

For a digit word $w$ of length $|w|$, let $V(w)$ be its integer value. Write $[d]^k$ for $k$ copies of digit $d$ and use $+$ between words for concatenation. Set
$ N_n = V([9]^(n+1))/10^(n+1), quad E_n = V([0]^n + [1])/10^(n+1). $

#section[Theorem 1　The unique correction]
For every $n in NN$, we have $N_n < 1$, $E_n>0$ and $N_n+E_n=1$. Among functions $NN -> QQ$ with pointwise addition, $E$ is the unique solution of $N+E=bold(1)$.

*Proof.* Put $A_k=V([9]^k)$. From $A_0=0$ and $A_(k+1)=9 dot 10^k+A_k$, induction gives $A_k=10^k-1$. The leading zeros of the second word affect its width alone. Its integer value is 1. Thus $E_n=10^(-(n+1))$ and $N_n=1-E_n$. Each gap is strictly positive. If $N+C=bold(1)$, cancelling $N_n$ at each tick yields $C=E$. $square$
#verify("strict · complement · dynamic · unique_correction")

#pagebreak()
#outline("02", "Which digits does the machine emit?")
The two words of Theorem 1 describe the desired output. Can a running machine commit to an irreversible prefix and still produce the right word at any later stop? Numerical values alone cannot answer this question. For example, the strings 1.0 and 1.00 have the same value and different last places.

#section[2　The dynamic number model]
We use the stoppable decimal generator of [4]. Its parameters are $(I,S,W)$ with $I in ZZ$, $S in QQ$, $W in NN$ and $10^W S in ZZ$. The last condition puts the moving coefficient on the specified decimal grid. A stopped frame consists of a sign bit, a natural whole part and a list of fractional digits. The existing theorems #code("exact_value") and #code("stop_width") give
$ R_n = I + S/10^n, quad "fractional width" = W+n. $

Synchronous addition adds the fixed parts and moving coefficients separately and takes the larger width. For our three states $|S|<1$, so the strict waiting criterion already holds at tick zero.

#numbertable((1.15fr,1.5fr,1.05fr,1.05fr,1.2fr),
  [State], [$(I,S,W)$], [Prefix], [Suffix], [Whole part],
  [$X$  Nines], [$(1,-1/10,1)$], [$[9]^n$], [$[9]$], [$0$],
  [$Y$  Unit], [$(0,1/10,1)$], [$[0]^n$], [$[1]$], [$0$],
  [$Z$  Sum], [$(1,0,1)$], [$[0]^n$], [$[0]$], [$1$],
)

#section[Theorem 2　From prefixes to complete frames]
At every tick $n$ the three states have emitted the fractional prefixes in the table. On stopping, each sign bit is false. The fractional lists are $[9]^(n+1)$, $[0]^n + [1]$ and $[0]^(n+1)$ respectively. Their frames decode to $N_n$, $E_n$ and $1$.

*Proof.* By #code("WaitTime.minimal") all three waits are zero. Expanding #code("emitted") gives a 9 for the negative moving coefficient of $X$ and a zero for the other two. The initial values are $9/10$, $1/10$ and $1$. Encoding their fractional parts at width one gives 9, 1 and 0. Apply #code("Online.flush") to append each suffix to its prefix. Decoding the first two frames gives the inputs of Theorem 1. The exact sum follows by #code("Unified.online_sum"). $square$

#notice("What equality retains")[The merged state equals the input state for 1.0. Its width exceeds that of the bare integer 1 by one place. The numerical trajectories agree. Uniqueness in Theorem 1 concerns numerical trajectories.]

A halted machine stays frozen. Repeatedly reading the first stop of the second machine always gives $1/10$. Section 4 uses the entire family of fresh runs.
#verify("state · immediate · prefixes · suffixes · frames · readings")

#pagebreak()
#outline("03", "A one-tick discrepancy")
Writing three nines, then pairing them with three zeros followed by a 1, gives $0.999 + 0.0001 = 0.9991$. What must match is the fractional width at the two stops. The number of zeros between the decimal point and the 1 must be one less than the number of nines.

#section[3　Alignment and error]
Let $i$ and $j$ be the stop indices of two independent runs. A cross-stop sum compares two decoded rationals. The generator merge itself still uses one shared clock. Measure error in units of the correct gap $E_i$, starting from the signed difference
$ D_(i j) = N_i + E_j - 1 = E_j - E_i. $

#notice("Theorem 3")[The sum equals one exactly when $i=j$. A late second stop leaves at least nine tenths of the gap unfilled. An early second stop overshoots by at least nine times the gap. Both bounds are sharp.]
$ j>i ==> -D_(i j) >= 9/10 E_i, quad j<i ==> D_(i j) >= 9 E_i. $

*Proof.* Since $E_(k+1)=E_k/10$ and $E_k>0$, the sequence $E$ strictly decreases. Hence $E_j=E_i$ if and only if $i=j$. For $j>i$ we have $E_j <= E_(i+1)=E_i/10$. For $j<i$ we have $E_j >= 10 E_i$. Substitute these bounds in the signed difference. Adjacent stops attain the respective bounds. $square$

#numbertable((1.4fr,1fr,1fr,1.1fr,1fr),
  [Second stop], [$N_2$], [$E_j$], [Sum], [$D_(2j)/E_2$],
  [One tick early], [0.999], [0.01], [1.009], [$+9$],
  [Aligned], [0.999], [0.001], [1.000], [$0$],
  [One tick late], [0.999], [0.0001], [0.9991], [$-0.9$],
)

#section[Corollary　Which clocks preserve the identity?]
Let $f,g:NN -> NN$ be arbitrary stop selection functions. They need not be monotone. Apply Theorem 3 at each index and use function extensionality to obtain
$ (forall n, N_(f(n)) + E_(g(n)) = 1) <=> f = g. $

Equal rates alone do not suffice. Take $f(n)=n$ and $g(n)=n+1$. Both stops advance one place at a time, yet every sum lies below one. The absolute error tends to zero while the shortfall measured in units of the missing digit stays at $0.9$. The limit loses this information.
#verify("alignment · late · early · sharp · clocks · late_limit")

#pagebreak()
#outline("04", "Two values of the same sequence")
#section[4　Real limits and hyperreal classes]
Embed the rational readouts in the reals. The ordinary real meaning of the recurring decimal is its limit. Theorem 1 and geometric convergence give
$ lim_(n -> oo) N_n = 1, quad lim_(n -> oo) E_n = 0, quad lim_(n -> oo) (N_n + E_(n+1)) = 1. $
The last expression has the same limit even though the two stops never align.

For the second interpretation take Mathlib’s free ultrafilter $cal(U)$ on $NN$ [5]. Write $[a]_cal(U)$ for the ultrapower class of a real sequence $a$. Two sequences represent the same hyperreal exactly when their set of matching indices belongs to $cal(U)$. Let $x=[N]_cal(U)$ and $epsilon=[E]_cal(U)$. These are also the classes of the actual readouts of the two machines in Section 2.

#notice("Theorem 4")[In this hyperreal field $x<1$, $epsilon$ is a positive infinitesimal and $x+epsilon=1$. Their standard parts are 1 and 0, respectively.]

*Proof.* Theorem 2 identifies all stopped values. Pointwise positivity gives $epsilon>0$. For each positive real $r$, the inequality $E_n<r$ holds for all sufficiently large $n$. A free ultrafilter contains every cofinite set, so $epsilon<r$. The pointwise identity of Theorem 1 passes to the ultrapower and gives $x+epsilon=1$, hence $x<1$. Real convergence gives the standard parts. $square$

#section[Theorem 5　Which discrepancies survive?]
For any two stop selection functions as in Section 3,
$ [N compose f]_cal(U) + [E compose g]_cal(U) = 1 quad <=> quad { n in NN | f(n) = g(n) } in cal(U). $

*Proof.* Ultrapower addition acts term by term. By Theorem 3 the set where the sum equals one is exactly the set where the two clocks agree. Apply the definition of the quotient. $square$

Take $f(n)=n$ and change only $g(0)$ to 1, with $g(n)=n$ elsewhere. The first sum is $0.91$. All later sums equal one, so the real limit is one. Pointwise equality fails, yet the agreement set misses just one index and ultrapower equality holds. A permanent one-tick delay gives an empty agreement set, so ultrapower equality fails too.

For arbitrary sampling, Theorem 5 concerns the sum alone. If $f=g=0$ constantly, the second term stays at $0.1$. The positive infinitesimal in Theorem 4 uses the original sequence.

#notice("Conclusion")[Pointwise observation detects every mismatch. The ultrapower tests agreement through the chosen ultrafilter. The real limit retains just the limiting value. The title and the real identity address different evaluations.]
#verify("real_limits · hyper_result · hyper_clocks · first_exception · hyper_late_ne")

#pagebreak()
#outline("05", "Prior work and verification")
#section[5　What this paper establishes]
Katz and Katz [1] compare the real limit and the ultrapower class of the nines in equations (8.1) and (8.2). Wenmackers [2] gives both the nines and the moving unit explicitly and identifies the infinitesimal difference from one. Ely [3] records a student reasoning about the position of a 1 following a string of zeros. The interview illustrates the ambiguity of the notation.

Starting with the stoppable generators of [4], we connect executable prefixes and terminal digits to exact readouts, sharp errors and an ultrapower criterion for clocks. We make no priority claim for the numerical phenomenon or the formalization. The interpretation marked $D$ is a convention. Lean checks deductions under given definitions. It cannot choose a meaning for the dots.

#section[6　How to verify the claims]
Start with #code("DNT.Nines.title") in #link(addr + "/blob/v1.0.0/Hyper/Nines.lean")[Hyper/Nines.lean]. It combines inequality of functions, exact correction, the hyperreal result and the real limit. The separate theorem #code("strict") proves $N_n<1$ at every tick.
#numbertable((1.35fr,2.1fr),
  [Object], [Definitions or proofs],
  [Words and remainder], [#code("ClassicalChecks.nines_exact, remainder")],
  [Stopping and merging], [#code("Online.flush, Unified.online_sum")],
  [Clocks and ultrapower], [#code("Nines.sharp, Nines.hyper_clocks")],
)
The library contains 197 theorems in 17 modules, including 28 in the new module. Seven #link(addr + "/blob/v1.0.0/Checks/ReadoutAudit.lean")[supplementary proofs] check results against raw digit lists and verify the limit with one exceptional stop. The only permitted axiom dependencies are #code("propext"), #code("Classical.choice") and #code("Quot.sound").

With Lean 4.12.0 and the pinned Mathlib dependencies ready, run #code("lake build Hyper") and #code("python3 -B audit.py"). The latter recompiles project modules and checks axiom reports. See the #link(addr + "/tree/v1.0.0")[repository guide]. Rendering, translations and bibliography lie outside the formal proof.

#section[References and sources]
#include "references.typ"
#v(1fr)
#ui([Research note. The project initiator proposed the question and generation model. OpenAI Codex and AI agents contributed to formalization, writing, translation and review. This public preprint has not undergone human peer review.],size:8.9pt)
