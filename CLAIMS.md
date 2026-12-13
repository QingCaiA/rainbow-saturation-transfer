# 数学声明和形式化对照

[论文](PAPER.md) · [全部公开具名定理的类型和公理](verification/check.txt) · [审计入口](Audit.lean) · [独立内核重放](Replay.lean)

新声明统一位于 Rainbow.Link84。下表的源码链接直达相关定理或其定义所在文件。旧声明另写命名空间。数学中的有限图由任意类型、有限点集和邻接关系给出，假设的对称性与无自环性在形式化中明列。

| 对象或主张 | Lean 声明 | 核对重点 |
|---|---|---|
| 最小起点 | [Graph.Copy、Graph.Universal](Rainbow/Graph.lean#L16)，[Hinge.Order](Rainbow/OrdersIff.lean#L7)，[Preserved](Rainbow/Dichotomy84.lean#L11)，[Strict](Rainbow/Universal84.lean#L31) | 所有更大阶数和合法向量，按无向边比较颜色，合格起点集合取 IsLeast。保阶是固定图对的常数倍，严格比较量化每个自然数倍 |
| 定理 A 第 1 项 | [universal_law](Rainbow/Forest84.lean#L86)，[dichotomy](Rainbow/Dichotomy84.lean#L104) | 至少五点，退化度至多二，达到边数上限，有全邻点。Stable 量化任意有限点集上的保边单射。Stable7 只测恰加七点且诱导保留原图的连通缺一边扩张 |
| 覆盖等价及正向 | [feedback_of_cover、cover_of_feedback、all_extensions](Rainbow/Forest84.lean#L16)，[carry](Rainbow/Dichotomy84.lean#L55) | 以每个非空子集的低度点编码森林，补全方向要求至少两点。正向不规定原全邻点的像是反馈点 |
| 定理 A 第 2 项 | [every_middle](Rainbow/Universal84.lean#L71)，[Extension、extend_at](Rainbow/Universal84.lean#L46)，[Failure](Rainbow/Families84.lean#L10)，[AllLocal](Rainbow/Separation84.lean#L45) | 起始图只需通常的 $k^{4/3}$ 阶假设及饱和条件。结论记录原图诱导保留、规模、精确边数、连通、退化度上下界、整图阶、每个局部阶与严格损失 |
| 统一七点构造 | [wedge、sites、graft、grow_seven](Rainbow/Graft84.lean)，[trigger](Rainbow/Universal84.lean#L18)，[old_four、inherit_low、inherit_test](Rainbow/Inherited84.lean#L85) | 旧点放在和类型左侧，新点在右侧取 0 至 6。删除唯一的旧根到右 0 的边。原树中任意度至少二的连接位置均可用 |
| 定理 A 第 3 项 | [linear_transfer、not_preserved](Rainbow/Dichotomy84.lean#L32)，[nonedge、add_deg、add_conn](Rainbow/Boundary84.lean#L33)，[plus_two、unrestricted_law](Rainbow/Unrestricted84.lean#L27) | 任意扩张包含高退化度情形。严格下降的两点见证自身为退化度二，新增点先接非边两端，再添叶 |
| 引理 1 | [View.same、later、late_palette、one_late](Rainbow/Late84.lean) | 在全目标上一份分层信息，晚点同一对颜色，例外辐条至多一条 |
| 引理 2 | [View.before、cross、charge、outer_mark、long_charge、budget](Rainbow/Early84.lean) | 同层可能的第二种颜色须与右侧类型匹配，五点路径的两外边排除这一可能 |
| 引理 3 | [Pair、Long、Test](Rainbow/Witness84.lean)，[Heavy、Conflict、View.full、heavy_edge、no_test](Rainbow/Propagation84.lean) | 点互异约束只在每名连接点自己的见证内。匹配结论按给定的同一个根成立 |
| 定理 B | [exclude、simultaneous、upper、transfer](Rainbow/Transfer84.lean) 和 [cover_of_feedback](Rainbow/Forest84.lean#L32) | 阈值上界对每个 $k\ge65536$，先存在实现再量化全部目标。匹配下界需要树锥覆盖 |
| 引理 4 | [off_apex、local_structure_three](Rainbow/Local84.lean#L49)，[all_local](Rainbow/Separation84.lean#L52) | 所选 $r\ge3$ 点。先证饱和强制全辐条，再允许任意选边，通过逐行相等转移所有合格起点 |
| 定理 C | [Hidden、Witness、incompatible、converse](Rainbow/Converse84.lean)，[small](Rainbow/Small84.lean#L33)，[drop](Rainbow/Transfer84.lean#L69)，[high_loss](Rainbow/Separation84.lean#L33) | 假设有树锥覆盖、一个缺辐条和 Reject。见证允许非诱导。三四点子图经重标号复用小图定理 |
| 三本书与两个扇图 | [stars_witness、paths_witness、stars_local、paths_local](Rainbow/Examples84.lean)，[three_books、two_fans](Rainbow/Families84.lean#L127)，[seven](Rainbow/Large84.lean#L38) | 三个额外页数独立，或第一扇在指定点添任意多叶。最后一条单独构造了大小恰差七的饱和块 |

## 复用结果

* [Hinge.maximum_laws](Rainbow/OrdersIff.lean#L89)、[Hinge.exact_completion](Rainbow/Blocks.lean#L20) 和 [Hinge.decide_apex](Rainbow/Decision.lean#L18) 给出起始图的分类。图形条件见 [Canopy.Bottleneck](Rainbow/Classification.lean#L74)。
* [Canopy.construct](Rainbow/Layers.lean)、[Canopy.lower](Rainbow/Root.lean)、[Canopy.gap](Rainbow/Orders.lean#L67) 给出分层配额、树锥下界和尺度分离。三角形、菱形采用 [Hinge.classification](Rainbow/Decision.lean#L51)。
* [Graph.linear_lower](Rainbow/LinearLower.lean) 与 [Cone.noncone](Rainbow/Forcing.lean#L106) 用于不限制扩张的边界。[来源哈希](verification/upstream.tsv) 覆盖直接复用的文件。

数字程序及图示不作为任何 Lean 输入。未覆盖的候选只报告检验状态。
