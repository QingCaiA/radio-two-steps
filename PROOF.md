# Proof guide and correspondence with Lean

All names below live in `Radio`. For the exact binders and universes see [Lean's output](verification/statements.txt). Each argument described here is implemented in the linked proof sources. The historical comparison is separate.

## 1. From the original graph to a local rule

In [Cover](Radio/Cover.lean), `Labels E k f` bounds each integer label between $0$ and $k$, imposes `Gap` on adjacent vertices, and requires distinct neighbours of a common vertex to have distinct labels. An adjacent pair among those neighbours already satisfies the stronger edge requirement. This is the usual palette convention for minimum span. In [Exact](Radio/Exact.lean), `Edge a b n m` tests $|n-m|=a$ or $|n-m|=b$. The proposition `Exact` requires a witness and quantifies over **all** competing labelings and palette bounds.

For $0<a<b$, `graphIff` identifies this graph predicate with [`Valid`](Radio/Defs.lean). At every $n$ it checks the range, the two forward edge gaps and four inequalities of labels, on the pairs

$$
(n,n+2a),\quad(n,n+2b),\quad(n,n+a+b),\quad(n+a,n+b).
$$

It does not assume these offsets give different distances. [`crossAt` and `liftGrid`](Radio/Line.lean) pull a span-six labeling back by $(i,j)\mapsto ai+bj$. The four neighbours of each grid point have distinct labels. We call this cross condition together with the range and edge gaps `Grid`.

## 2. The finite part of the rigidity proof

[Tables](Radio/Tables.lean) and [Local](Radio/Local.lean) work with a cross $(c,a,b,d,e)$ in centre, east, north, west, south order. The letters here are labels. A relation $R(c,a,b,e)$ remembers a centre, one arm, and both perpendicular arms. A frame requires the four cyclic readings of $R$. The starting relation tests the three edge gaps and pairwise distinctness of those three arms.

Write $u,v,w,z$ for northeast, northwest, southwest, southeast. A cross at each neighbour provides, respectively,

$$
R(a,c,z,u),\quad R(b,c,u,v),\quad R(d,c,v,w),\quad R(e,c,w,z).
$$

Each pass checks that for every central frame either the next frame holds or no such corners can exist. A bit for $(c,a,b,e)$ is stored at index $343c+49a+7b+e$. The three masks are **hints**. Soundness uses only the implications in `Local.pass1` through `Local.pass3` proved by kernel reduction and instantiated by `Local.stepAt`. The proof does not assume that enumeration finds every state or that a surviving state extends infinitely. [tables.py](tables.py) is supplied to make the choice of bits reproducible.

A last kernel check `Local.pass4` retains the northeast corner. In modular notation [`localLaw`](Radio/Local.lean) gives

$$
a+d=2c,\qquad b+e=2c,\qquad c+u=a+b \pmod{7}.
$$

The residues of $a-c$ and $b-c$ lie in $[2,5]$. No wraparound gap is imposed in the original labeling problem.

### How local are the first two equations?

[Radius](Radio/Radius.lean) defines a patch on $|i|+|j|\le r$ by checking all pairs at Manhattan distances one and two with both endpoints in the patch. `radiusFour` starts with crosses at centres of norm at most three and uses three passes, moving inward one layer at a time. It proves the two opposite-neighbour equations at the origin. `radiusThree` checks the following witness to their failure on the smaller patch. Rows are indexed by $i=-3,\ldots,3$ and columns by $j=-3,\ldots,3$.

```text
      6
    0 4 1
  1 5 2 6 3
0 6 3 0 4 1 6
  4 1 6 2 5
    5 3 0
      1
```

The sharp radius concerns those **two** equations. There is no assertion here about the least radius for the mixed equation or extension of the entire patch.

## 3. Integrating the equations

In [Grid](Radio/Grid.lean) the horizontal forward difference is invariant horizontally by the first equation and vertically by the mixed equation. The same argument with the axes exchanged gives constancy of the vertical difference. The proof applies induction in both directions on the integers. Subtract the linear part to obtain a constant modulo seven. The range selects unique representatives. Distinct arms exclude equal and opposite slopes.

Precisely, `gridIff` says that $F$ satisfies `Grid` iff

$$
F(i,j)=[F(0,0)+si+tj]_7,\qquad 2\le s,t\le 5,\quad s\ne t,\quad s+t\ne7.
$$

Here $[\cdot]_m$ denotes the least nonnegative residue. `affineGrid` is the forward direction. The converse checks the full cross condition.

For an onto projection $P$ from the grid to a loopless graph that maps the four arms bijectively onto each neighbourhood, [`labelsGrid`](Radio/Cover.lean) gives the pullback equivalence. Then `coverCriterion` says a labeling in $0,\ldots,6$ exists iff some admissible $si+tj$ has equal residues on any two points with the same $P$-image. Sufficiency uses a representative of each fibre. No translation symmetry of the fibres is required.

## 4. Integer rigidity and the exact minimum

Suppose $a,b$ are coprime. Choose $au+bv=1$ by [`bezout`](Radio/Bezout.lean). Evaluating the pullback at $(un,vn)$ gives

$$
f(n)=[f(0)+mn]_7,\qquad m=su+tv.
$$

[`lineRigidity`](Radio/Line.lean) proves the nonzero residue of $m$ and the slope conditions for $[ma]_7,[mb]_7$. `cancelSeven` and `lineFibers` give $f(i)=f(j)$ exactly when $i\equiv j\pmod7$. Applied to edges and two-step pairs this excludes zero residues for $a,b,a-b,a+b$ (`necessary`). The same affine description forces the label six to occur, giving `lowerSix` by enlarging any smaller palette to $0,\ldots,6$.

Conversely, when all four residues are nonzero, [`linearSix`](Radio/Scale.lean) chooses a slope in $1,2,3$ by cases on the unsigned classes of the steps. This recovers the earlier sufficient direction. The witness is $[mn]_7$. For arbitrary positive steps, `primitive` and `dilation` reduce to $a/d,b/d$ by restriction to multiples of the gcd and extension by $n\mapsto\lfloor n/d\rfloor$. These facts and the next construction give [`exactSpan`](Radio/Exact.lean).

## 5. A uniform construction for the complementary cases

[`roundedSeven`](Radio/Seven.lean) produces integers $k,D$ with $0<D\le2b$ for every primitive pair. The label is

$$
f(n)=\left[\left\lfloor kn/D\right\rfloor\right]_8 .
$$

The proof checks, for each offset $x$, an integer $q$ with
$hD\le kx-8Dq\le(8-h)D$. Take $h=2$ for $a,b$ and $h=1$ for $2a,2b,a+b,b-a$. The lemma `Seven.apart` uses the two floor inequalities at the endpoints. Thus the required lower bound survives rounding even for negative arguments.

For $b\ge16$ use the same Bézout relation and set

$$
D=2b,\qquad z=\lfloor(7a-4b)/16\rfloor,\qquad k=7-16zu.
$$

Subtracting $8D(zv)$ from $ka$ leaves $7a-16z$ in $[4b,5b]$. Subtracting $8D(-zu)$ from $kb$ leaves $7b$. These give the six inequalities by addition and subtraction. For $b<16$ a table indexed by $(b,a)$ encodes $10k+D$. The theorem `Seven.certified` quantifies over both finite indices and kernel-checks the denominator bound and all six tests whenever the hypotheses hold. `upperSeven` forgets the parameters.

[`shortOptimal`](Radio.lean) gives a positive period at most $16b$ for an optimum. Before dilation the constructed periods are seven in the six-span case and $8D$ in the other case. Scaling repeats the period on the enlarged integer axis. This is an existence bound.

## 6. Periods and finite circulants

Let $x=a/d$, $y=b/d$, $g=\gcd(d,p)$, $r=d/g$, $q=p/g$. [`component` and `componentFibers`](Radio/Periods.lean) apply the primitive result on $n\mapsto c+dn$. If $p$ is a period, so is $rp=dq$. On a component this forces $q\equiv0\pmod7$. Conversely, if $7\mid q$ then $r$ is a unit modulo seven. Consequently the good residue condition on $x,y$ also holds for $rx,ry$. Apply `linearSix` there and compose with $n\mapsto\lfloor n/g\rfloor$ to get period $p$. Theorem `periodSpectrum` quantifies over every integer shift, including zero.

In [Cyclic](Radio/Cyclic.lean) the vertices are integers in $[0,p)$, with edges the images of integer edges modulo $p$. Under $0<a<b$ and $2b<p$, distinct neighbours of an integer stay distinct on projection. The theorem `cyclicLift` proves equivalence for any palette bound by pulling back and descending periodic labelings. Theorem `circulantSix` combines this with the period test and lower bound. It determines when the finite optimum equals six. The integer upper bound of seven is not asserted for arbitrary finite quotients.
