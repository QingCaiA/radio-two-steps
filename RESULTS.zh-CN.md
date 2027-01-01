# 两个步长的整数距离图的最小 L(2,1) 标号跨度

任意两个不同正整数步长对应的最小标号跨度只有 6 和 7 两种。将两步长同时除以最大公因数后，检查所得两数及其和、差是否能被 7 整除，即可判定。

给定正整数 $a<b$。把所有整数当作顶点，两个数相差 $a$ 或 $b$ 就连边。给每个顶点标一个非负整数，要求相邻顶点的标号至少相差 2，图距离恰好为 2 的顶点标号不同。所需的最小跨度记作 $\lambda$。这里采用文献常用的归一化，跨度上限 $k$ 对应标号范围 $0,\ldots,k$。

## 完整分类

先令 $d=\gcd(a,b)$，再置 $x=a/d$、$y=b/d$。检查 $x,y,x-y,x+y$ 这四个整数。

* **四个数都不是 7 的倍数时，最小跨度为 6。**
* **其中至少一个是 7 的倍数时，最小跨度为 7。**

[主定理 exactSpan](Radio/Exact.lean) 对所有 $0<a<b$ 成立。它既证明存在这样的标号，又证明每个可行标号的跨度下界。[graphIff](Radio/Exact.lean) 核对了图论定义和证明所用局部条件的等价性。

**2026 年 12 月 24 日文献补注**　用 Klavžar 和 Vesel 的四行条带法补算，反复删去入度或出度为零的状态，从 1,248 点、912 边得到 56 点、56 边，均属模七仿射循环。排除无限条带上的跨循环过渡是这次补验。统一跨度七构造和有限半径结论另有论证。 [来源与原文](README.md)

## 证明要点

**模 7 条件的必要性。** 先处理互素的步长。假设存在跨度不超过 6 的标号 $f$，把它沿 $(i,j)\mapsto ai+bj$ 拉回无限方格。证明的关键是，所有满足条件的方格标号都具有如下形式。

$$
F(i,j)=[F(0,0)+si+tj]_7,\quad 2\le s,t\le5,\quad s\ne t,\quad s+t\ne7.
$$

方括号表示最小非负余数。证明用中心及四邻点构成的十字形，逐轮排除无法与相邻十字形共存的标号。Lean 内核核验了每一轮蕴含关系。由此得到两个轴向和一个混合二阶差分模 7 为零，再在两个方向上做整数归纳。这个推导允许一开始完全不假设周期。见 [局部推理](Radio/Local.lean)、[方格刚性](Radio/Grid.lean)。

回到互素步长，利用贝祖等式得 $f(n)=[f(0)+mn]_7$，且 $m$ 模 7 非零。因此两个点标号相同当且仅当其下标模 7 同余。四个受检数中只要有一个被 7 整除，就会冲突。见 [lineRigidity、lineFibers、necessary](Radio/Line.lean)。

**为什么跨度 7 一定够？** 对互素步长构造 $[\lfloor kn/D\rfloor]_8$。当 $b\ge16$ 时取 $D=2b$，利用贝祖等式使两个步长在模 8 圆周上的位移分别落在 $[2,5/2]$ 和 $7/2$。当 $b<16$ 时使用有理斜率表，Lean 对所有满足假设的下标验证六项不等式。最后用公因数分解处理一般步长。见 [roundedSeven](Radio/Seven.lean)、[dilation](Radio/Scale.lean)。

## 进一步结论及其范围

| 结论 | 适用范围和 Lean 凭据 |
|---|---|
| 局部条件的最小半径 | 在曼哈顿半径 4 的菱形中，中心的两对相反邻点各自的标号之和都与两倍中心标号模 7 同余。半径 3 有反例。[radiusFour 与 radiusThree](Radio/Radius.lean) 只就这两个等式讨论半径。 |
| 方格覆盖的一般判据 | 对满射且在每个邻域上为双射的方格覆盖，存在跨度至多 6 的标号，当且仅当某个满足上述斜率条件的线性式模 7 在每条纤维上为常数。[coverCriterion](Radio/Cover.lean) |
| 指定周期的充要条件 | 在跨度至多 6 时，存在以 $p>0$ 为周期的标号，当且仅当上述四项均通过，且 $p/\gcd(d,p)$ 被 7 整除。允许周期是最小周期的倍数。[periodSpectrum](Radio/Periods.lean) |
| 有限循环图 | 对 $2b<p$ 的模 $p$ 循环图，边由 $\pm a,\pm b$ 生成，上述周期判据恰好刻画最小跨度为 6 的情形。未分类更大最小跨度。[cyclicLift、circulantSix](Radio/Cyclic.lean) |
| 最优解的周期上界 | 整数距离图总有一个最优标号，其正周期不超过 $16b$。未主张常数最优。[shortOptimal](Radio.lean) |

## 选题依据和优先权

最早核实到的两步长专门结果是 [Tao、Gu、Xu，2005 年第 2 期](https://api.zbmath.org/v1/document/5026914)，给出一般范围 6 至 8，连续步长上界为 7。未取得 2004 年相关论文全文，也未核实首次公开到具体哪天。[Lam、Wang、Gu，IWOCA 2008，推论 4.2、4.3](https://www.academia.edu/116835377/L_2_1_labellings_of_integer_distance_graphs) 已证明模 7 条件的充分性，并给出部分模 8 情形的上界。[Čada 等，2012 年，表 8、9](https://arxiv.org/pdf/1207.4219#page=13) 和 [Korže 等，2022 年卷期](https://doi.org/10.1016/j.dam.2021.09.007) 推进了两族特例的计算。

这是有多篇论文直接研究的分类问题。未找到作者明确编号的同名猜想。查新未检出覆盖上述全部步长的同等或更强公式。[Klavžar 与 Vesel 2003 年的条带计算](https://users.fmf.uni-lj.si/klavzar/preprints/vesel-dam-2003.pdf#page=9) 与刚性和有限情形非常接近，相关结论可能已隐含在较早结果中。一般标号理论也已有 Lean 形式化。**不宣称全球首创、首次形式化或已经同行评审。** [逐项查新记录](PRIORITY.md) 列出了相邻结论、方法、代码和检索局限。

## 核验

在 Lean 4.36.0 上执行 `python verify.py --record`。仅使用 Lean 自带库和 Python 标准库。

* [干净构建](verification/build.txt) 与 [空环境内核重放](verification/replay.txt) 均退出 0。
* [37 条公开定理的签名和公理清单](verification/statements.txt) 已逐条生成。[全模块审计](verification/axioms.txt) 检查 14 个模块、345 个声明，含自动生成的辅助声明。仅出现 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理的子集。无自设公理或证明占位。
* [表格复算](verification/tables.txt) 用于复现候选数据。局部蕴含、小步长构造和半径 3 反例均另有 Lean 内核证明。[输入哈希](verification/sha256.txt) 用于核对所检版本。

完整证明导读见 [PROOF.md](PROOF.md)。研究和形式化使用 OpenAI Codex 完成。
