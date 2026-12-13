# 查新、先例与主张边界

核对日期为北京时间 2026 年 12 月 13 日。比较单位是原问题的量词、数学结论、证明手段和形式化范围。本文“新增”均指对下列已定位版本的可核查增量。未做首创、独立审稿或期刊水平认定。

## 公开时间和已知解答

* [Gyárfás、Pálvölgyi、Patkós、Wales](https://arxiv.org/abs/1903.04380) 于 2019-03-11 提交 Gallai 染色的逐色分布研究。[Feffer、Fu、Yan](https://arxiv.org/abs/1910.13623) 于 2019-10-30 提交改进。两者为 Wu–Yan 所引的三角形先例。[Yan 的单作者稿](https://arxiv.org/abs/2303.10748) 在 2023-03-19 首次提交，2023-09-12 撤回。没有把它当作独立有效证明。
* [Jun Yan 的 Warwick 报告](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) 封面署期 2023-05-19，第 4 页从连通图入手，第 31 页询问退化度二情形。署期不能确定首次上传日。
* [Zhuo Wu、Jun Yan 的合著预印本](https://arxiv.org/abs/2309.05606) 的 v1 记录为 2023-09-11 16:41 UTC。[第 2 页](https://arxiv.org/pdf/2309.05606v1#page=2) 定义 1.3 用一般图、正整数颜色数、从最小起点起的所有阶数、向量的全部非负整数项和最后的存在量词。引理 1.4 已证明子图单调性。问题 1.5 问有限性和增长阶。三角形、森林、高退化度和退化度二的一般上下界在原文已有结果。本文的保阶问题是沿该问题和树锥分类提出的细化，未查到原作者以同一措辞提出七点命题。
* [Bickle，2012](https://doi.org/10.7151/dmgt.1637) 的[原文](https://bibliotekanauki.pl/articles/743285.pdf)讨论极大退化图，特别是边数、全邻点、删点降阶以及与 $k$-树的差异。本文不主张最大边数刻画、树锥结构、删点成森林或贪心补全本身新颖。本文的“饱和”只指退化度上界下达到最大边数，不能替换为一般的禁图饱和性。

## 同系列固定版本逐项比较

下列仓库均为同账号的前置或同期公开工作。逐一核对了可公开访问的提交。按北京时间均在 2026-12-13 核对。它们之间并不构成独立同行验证。完整继承的是第三行的 Lean 代码，其他项目按相关定义、定理和验收记录比较。

| 对象 | 最接近的固定版本 | 增量判断 |
|---|---|---|
| 书与菱形 | [共点书图 25b90c5](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | 共点双菱形已能从三角形阶降到 $k^{4/3}$。仅有共点书图不能解释一个非邻接连接点同时连到三个书脊对端时的 $k^{5/4}$ 阶 |
| 引理 1–3 与定理 B | [树锥 5447fd8](https://github.com/QingCaiA/rainbow-cone-trees/tree/5447fd8bfdf435a73db15936f04dc81cf409de5e)，特别是 [Restriction](https://github.com/QingCaiA/rainbow-cone-trees/blob/5447fd8bfdf435a73db15936f04dc81cf409de5e/Rainbow/Restriction.lean) | 分层实现、外层主色、同层右团、树锥下界、指数和常数已有。先前对一整个锥的连通底树用统一层号。这里保留非邻点 $z$ 的层与颜色信息，比较不同底分量。在晚点删除一条例外辐条后仅余一色，早中点给出两色或一色限制，由此推出连接点间的匹配条件 |
| 定理 A 正向与七点反向 | [饱和图分类 50e6d74](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315)，特别是 [block_order](https://github.com/QingCaiA/rainbow-two-tree-orders/blob/50e6d74f98c8a4d3db984a2d5ae6671891903315/Rainbow/Blocks.lean#L79) | $P(T)$ 判据、已有 $5/4$ 阶饱和块且外图可补成锥时保阶，均属已知。只代入该充分条件无法处理本次七点扩张，因为它的每个含环饱和块都更高阶。新增主张是对每个 $4/3$ 阶饱和起点给同一规模的诱导扩张，仍有单点消环、连通和缺一边限制，且同时控制所有局部块 |
| 定理 A 不受限分支 | [无全邻点的饱和子图 e19cdb0](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81) 及上行 | 缺边两端外接一个点即产生无全邻点饱和子图，再添叶即可。该分支是已有定理的短推论，用作失效边界，不作主要创新 |
| 联合判据 | [七标签 4ba8943](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86) 与 [五标签 a052d9d](https://github.com/QingCaiA/rainbow-joint-realizations/tree/a052d9db4632a69c561ffe34d10a9b26396a5f16) | 两种配额实现可给出共同必要条件，适用于排除超线性。本文用一份分层实现，给出超线性区间内部的严格降阶。两份副本或两种次序无须等同 |
| 引理 4 和定理 C | [缺口 b2be428](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3) 与 [根重叠 da04857](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9) | 已有缺一边无三角形的线性分界，且已知线性阶不一定由线性饱和块解释。本文两族有三角形，给另一个分界。饱和块取等是简单计数，反向检验结合既有饱和分类。结论限定在给出树锥覆盖和所列连接障碍的范围 |
| 连接与匹配 | [多根 7243d61](https://github.com/QingCaiA/rainbow-root-expansion/tree/7243d610a7ce2451cf22d10b83aa8942be623158)，[一重细分 86b5c30](https://github.com/QingCaiA/rainbow-matching-cuts/tree/86b5c303d2b05559e2d15530eeb55a2fd7d2bd82) | 前者利用长路径作正向延伸，后者在细分前底图上删匹配。这里测的是同一顶点的邻域内三点或五点路径及外部连接点的邻接，匹配条件作用在目标图的具体顶点集 |
| 最高阶判据 | [菱形森林 d881f4b](https://github.com/QingCaiA/rainbow-diamond-forests/tree/d881f4b92cfae9a2958839619b2d45599c3d71c0) | 该文的十二点例由三块点不交菱形和桥构成，已排除三角形阶。本文两个短扇的十二点例是另一张图。没有由新定理推断旧十二点例的精确阶 |
| 近期补充 | [共同邻点与图 C 7a8fe48](https://github.com/QingCaiA/rainbow-joint-books/tree/7a8fe48972e0aa5b6b433bf9bd8f82611b832595) 与 [删边预算 b486c07](https://github.com/QingCaiA/rainbow-deletion-budgets/tree/b486c076d764ee1b247e1371da622056bca16b5c) | 前者检验具有多个共同邻点的相邻点对，研究线性分界。后者研究在允许删损下同时强迫的副本数。本文不认领它们的结论，也没有将上界当作精确阶 |

## 其他可能覆盖本结论的定理

全局或局部限色下的强迫与逐向量回避的量词不同。[Böttcher、Kohayakawa、Procacci，2010-07-21](https://arxiv.org/abs/1007.3767) 的单色上限依赖宿主阶和最大度，[Ehard、Glock、Joos，2019-07-23，定理 1.2](https://arxiv.org/pdf/1907.09950#page=2) 另有逐点限色假设。两者均未提供这里任意配额的回避实现。[Cao、Lu、Zhang，2026-08-05，8 月 20 日修订](https://arxiv.org/abs/2608.04845) 讨论固定色数的随机图熵转移。反 Ramsey 数、Gallai–Ramsey 数、正常边染、局部均衡与随机计数论文均需另查向量量词。未将它们当作本问题的直接前向引文。

## 引用、代码与检索盲区

核对原始论文和参考文献后，以题名、作者、arXiv 编号、两种 colour/color 拼法和等价结构交叉查询。证明完成后又查了 rainbow H-free、prescribed colour class sizes、distribution sequence、2-degenerate、maximal / near-saturated、tree cone、one feedback vertex、book、fan、missing spoke、extension、$g(H,k)$、two-tree、five fourths、quota threshold。没有定位到可以代替本次七点扩张或同时排除三类连接结构的独立原文。

* 按预印本编号和 DOI 反查。[OpenAlex](https://api.openalex.org/works?filter=cites:W4386655748)、[DataCite](https://api.datacite.org/dois/10.48550/arXiv.2309.05606?include=citations)、[OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.48550/arXiv.2309.05606) 在核对时均返回 0。Semantic Scholar 返回 HTTP 429，Google Scholar 未取得可复核结果。预印本与期刊记录可能没有合并，零计数不能说明没有后续工作。
* GitHub 仓库 README 检索 rainbow 和 quota thresholds 限 Lean 返回七库，rainbow H-free 与 distribution 返回一库，均在同账号。精确编号查询未命中。GitHub 代码检索还以 rainbowColorThreshold、cubeScale、FiveFourths、missing spoke 和相关 TeX 词组交叉检查。它甚至漏掉已知源码，因而没有用其零结果判定优先权。
* 另按固定指针直接读取 [Google DeepMind formal-papers-2023 的 2309.05606 目录](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606)。所核提交的时间为 2026-12-11 UTC，并非首次形式化日期。Defs 有子图单调性，DegeneracyTwo、Triangle、Trees 和 MinDegreeThree 已有原论文相关定理。故原定义、基本单调性、三角形界和原文退化度二一般界均已有独立形式化。没有在该目录定位到本次保阶充要条件。

**结论分级。** 数学上，以七点统一构造和连接点限制为主要增量。方法上，配额选择、树锥强迫和分层实现沿用既有证明，新增部分是抽取和传播局部限制。形式化上，提交给出这些加强的 Lean 证明及重放记录。现有证据不足以声称任何一项为全球首次。更大图类的逐图精确判定和最优扩张规模仍需后续论证。
