# When does a saturated subgraph determine a rainbow quota threshold?

[中文成果说明](README.zh-CN.md) · [Paper and proofs in Chinese](PAPER.md) · [Theorem map](CLAIMS.md) · [Related work](PRIORITY.md) · [Lean log](verification/check.txt)

**Seven new vertices suffice to lower the threshold of every saturated graph of order $k^{4/3}$.** The extension is induced on the original vertices, connected, 2-degenerate and one edge short of saturation. It still has a vertex whose deletion leaves a forest. Every cyclic saturated subgraph has a strictly larger threshold order than the whole extension.

For fixed $H$, the threshold $g(H,k)$ is the least starting order such that for every larger or equal $n$ and every ordered vector of $k$ nonnegative quotas summing to $\binom n2$, there is a colouring of $K_n$ meeting all the quotas and avoiding a copy of $H$ with pairwise distinct edge colours. Extra edges are allowed. See [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). For $B\subseteq H$ one always has $g(H,k)\le g(B,k)$. We ask when the reverse inequality holds up to a constant depending on the fixed pair.

## The classification

Let $B$ be a graph on $m\ge5$ vertices of degeneracy at most two with $2m-3$ edges. We use *saturated* in this edge-count sense.

* **Arbitrary extensions.** All extensions preserve the order precisely when $B$ has no universal vertex, equivalently when its order is linear. Otherwise adding a common neighbour to a nonedge and a leaf at that neighbour gives a linear example. This part follows easily from earlier results. [Lean](Rainbow/Unrestricted84.lean#L113)
* **Extensions with a feedback vertex.** Suppose $B$ has a universal vertex $a$. All such extensions preserve the order precisely when $g(B,k)=\Theta_B(k^{5/4})$. Equivalently, the tree $B-a$ contains a four-vertex path and no edge with both ends of degree at most two belongs to all such paths. Testing just connected induced extensions with seven extra vertices, one edge short of saturation and with a feedback vertex, is equivalent. [Lean](Rainbow/Forest84.lean#L86)

In the remaining case $g(B,k)=\Theta_B(k^{4/3})$. Take any vertex $b$ of degree at least two in $B-a$. Add two disjoint three-vertex paths, joining all six vertices to $a$. Join a seventh vertex $z$ to the two new centres and to $b$. Leave $az$ absent. [The resulting graph](Rainbow/Universal84.lean#L71) has order $k^{5/4}$. The figure shows the graph with $a$ removed, using a three-leaf star for the old tree.

![Seven-vertex extension](transfer.svg)

The [local argument](Rainbow/Propagation84.lean) also applies to two disjoint five-vertex paths in one neighbourhood. A further obstruction uses adjacency between different connectors. The [simultaneous upper bound](Rainbow/Transfer84.lean#L29) is valid for arbitrary targets with these obstructions. We do not classify all graphs of degeneracy two, all graphs one edge short of saturation, or the smallest possible number of new vertices.

## Verification

Install Python 3.10 or newer, Git and the Lean release in [lean-toolchain](lean-toolchain). Run the following from a fresh checkout, keeping the [pinned manifest](lake-manifest.json).

~~~sh
lake exe cache get
python verify.py
python inspect_graph.py --self-test
~~~

An existing matching set of the nine Git packages with compiled caches can be reused with the following command in place of the first two commands.

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The driver runs Lean 4.19.0 with one worker and treats warnings as errors. It checks the revisions and tracked status of the external packages. The first stage verifies the [upstream hashes](verification/upstream.tsv) and compiles the 103 inherited modules. The second checks the entire source inventory, builds all remaining modules in the same fresh directory, prints every public named theorem and lemma with its transitive axioms, and checks the axiom union of all declarations. The replay driver loads a separate base environment with only external imports and resubmits all distinct project declarations. It rejects unsafe or partial declarations, project axioms, conflicting duplicates, and missing replay results. The pinned Lean installation and external package artefacts are trusted. The verification script can write a new log on success by adding the flag `--record`.

The recorded run covers [123 modules and 502 public theorem or lemma commands](verification/check.txt#L128), including 78 new ones. The [axiom audit](verification/check.txt#L3210) found only propext, Quot.sound and Classical.choice. The [kernel replay](verification/check.txt#L3337) verified 2,297 unique declarations, including 1,838 theorems. Two sibling modules generated the same equation theorem, checked for identical type and proof before deduplication. [Final checks and input hashes](verification/check.txt#L3338)

The optional graph inspector accepts a JSON file with keys “order” and “edges”, using zero-based vertices and pairs of integer labels.

~~~sh
python inspect_graph.py --input graph.json
~~~

It searches for the three sufficient obstructions by direct enumeration, intended for small instances. A negative response does not decide the order. [Sample runs](verification/examples.json) include the two families, a test of the matching obstruction, two controls, and checks on 5,910 increasing labelled base trees. No computed output enters the formal proofs.

QingCaiA, 13 December 2026. OpenAI Codex contributed to the research, proofs, formalization, verification and writing. This is a research preprint with no claim of global priority or independent peer review. Code under MIT, text and figure under CC BY 4.0. [Notices and attribution](NOTICE.md)
