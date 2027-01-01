# Minimum L(2,1) spans for integer distance graphs with two steps

The minimum span is six or seven for every pair of distinct positive integer steps. After division by their greatest common divisor, the steps and their sum and difference determine the answer modulo seven.

Lean 4.36.0, standard library only. [中文说明](RESULTS.zh-CN.md) · [Proof and statement map](PROOF.md) · [Priority review](PRIORITY.md) · [Kernel record](verification/replay.txt)

Join two integers when their absolute difference is $a$ or $b$, with $0<a<b$. An $L(2,1)$-labeling assigns nonnegative integers, with a gap of at least two across an edge and unequal labels at graph distance two. Its minimum possible span is $\lambda$. Set

$$
d=\gcd(a,b),\qquad x=a/d,\qquad y=b/d.
$$

**Theorem** ([`Radio.exactSpan`](Radio/Exact.lean)). The answer is

$$
\lambda(D(a,b)) =
\begin{cases}
6 & \text{if none of }x,\ y,\ x-y,\ x+y\text{ is divisible by }7,\\
7 & \text{otherwise.}
\end{cases}
$$

Span six uses the palette $0,\ldots,6$. The theorem proves attainability and rules out every smaller palette. The normalization matters, including when $7$ divides the gcd.

**Literature update · 24 December 2026.** The width-four strip in [Klavžar and Vesel, proof of Theorem 4(iii)](https://users.fmf.uni-lj.si/klavzar/preprints/vesel-dam-2003.pdf#page=9) yields a short route to the span-six obstruction. A supplementary enumeration here repeatedly removes states with no incoming or no outgoing edge. Of 1,248 states and 912 edges, 56 states and 56 edges remain, all on the affine seven-cycles. This additional check excludes transitions between cycles on a bi-infinite strip. The uniform span-seven construction and finite-radius results require separate arguments.

The sufficient condition for six appears in [Lam, Wang and Gu, Corollary 4.2](https://www.academia.edu/116835377/L_2_1_labellings_of_integer_distance_graphs). Here a rigidity argument supplies necessity. A separate rounded construction gives the uniform ceiling of seven. The two arguments together settle the value for every pair. This is a classification problem studied in print at least since [Tao, Gu and Xu (2005)](https://api.zbmath.org/v1/document/5026914). The search found no earlier full formula. Some parts are very close to earlier strip computations. No global priority or peer-review claim is made.

## What else is proved

| Result | Scope | Proof |
|---|---|---|
| All square-grid labelings in $0,\ldots,6$ are affine modulo seven, with the exact slope constraints | No periodicity hypothesis | [gridIff](Radio/Grid.lean) |
| The two opposite-neighbour sum identities at the centre hold on every radius-four diamond. A radius-three example violates them | Manhattan metric | [radiusFour, radiusThree](Radio/Radius.lean) |
| Six-span feasibility on any graph covered by the grid is equivalent to an admissible linear form being constant on the fibres | A locally bijective, onto grid map | [coverCriterion](Radio/Cover.lean) |
| In the primitive case each six-span labeling is affine and two labels coincide exactly on equal residues modulo seven | $\gcd(a,b)=1$ | [lineRigidity, lineFibers](Radio/Line.lean) |
| At span six a period $p>0$ is possible exactly under the good residue condition above and $7\mid p/\gcd(d,p)$ | Includes disconnected graphs. A period need not be least | [periodSpectrum](Radio/Periods.lean) |
| The same test characterizes optimum six on the finite circulant with jumps $\pm a,\pm b$ | $0<a<b$, $2b<p$. Larger optima are left open here | [circulantSix](Radio/Cyclic.lean) |
| There is an optimal labeling with a positive period at most $16b$ | All pairs. No claim of best constant | [shortOptimal](Radio.lean) |

## Reproduce

Use the toolchain in [lean-toolchain](lean-toolchain) and Python 3.10 or newer. No additional Lean or Python packages are required. From a checkout run

```sh
python verify.py
```

The script copies only source inputs to a clean directory. It verifies the theorem list, rejects proof escapes, builds the project, prints signatures and axioms, traverses dependencies of **every** project declaration, and replays the imported environment from scratch. The final Python cross-check regenerates hints. Only Lean proves the implications used about those hints. To refresh the logs run `python verify.py --record`.

The underlying Lean commands are

```sh
lean --version
lake --version
lake build
lake env lean Statements.lean
lake env lean --run Audit.lean
lake env leanchecker --fresh --verbose Radio
```

[Build](verification/build.txt) · [37 statements and axiom reports](verification/statements.txt) · [14 modules and 345 declarations](verification/axioms.txt) · [Fresh replay](verification/replay.txt) · [Hint check](verification/tables.txt) · [Input SHA-256](verification/sha256.txt)

The only axioms encountered are a subset of `propext`, `Classical.choice`, and `Quot.sound`. The replay uses Lean's own kernel. It rechecks the environment using the same kernel implementation. The formal development and exposition were produced with OpenAI Codex. The proofs are checkable locally, while historical priority and the match to the intended problem require human assessment.
