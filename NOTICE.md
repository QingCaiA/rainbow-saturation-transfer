# Attribution and licences

QingCaiA, *When does a saturated subgraph determine the order of a rainbow quota threshold?* Research preprint, 13 December 2026. OpenAI Codex contributed to the mathematical investigation, proofs, Lean 4 formalization, verification, software, literature comparison and writing. There has been no independent peer review.

Copyright © 2026 QingCaiA. Code, scripts and build files are covered by the [MIT licence](LICENSE). The paper, documentation, figure and explanatory material are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). When reusing that material, credit QingCaiA, identify changes and link to the licence.

## Sources

* The immediate source for 103 Lean modules, the toolchain and build configuration, the Git rules, licence and replay program is [QingCaiA/rainbow-two-tree-orders, 50e6d74](https://github.com/QingCaiA/rainbow-two-tree-orders/tree/50e6d74f98c8a4d3db984a2d5ae6671891903315). The [file hashes](verification/upstream.tsv) identify unchanged files. The upstream [notice](https://github.com/QingCaiA/rainbow-two-tree-orders/blob/50e6d74f98c8a4d3db984a2d5ae6671891903315/NOTICE.md) traces the tree cone, book, triangle-tree and earlier libraries. All retain the same copyright and permission notice in LICENSE.
* Nineteen new modules have file names ending in 84.lean. Parts of Late84 adapt the case analysis of Restriction. Transfer84 adapts threshold arguments from Orders. Separation84 includes the rate comparison from Transition. The library entry point, audit inventory and verification driver have been adapted. The driver verifies the pinned base sources first, then checks and builds the extension in the same fresh directory. Replay.lean is unchanged.
* Lean 4.19.0 and the nine packages locked in the [manifest](lake-manifest.json) are external. Their licences remain applicable. Mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq and batteries are Apache-2.0, Cli is MIT. No dependencies or binary caches are redistributed.
* The linked papers and independently developed formalizations are bibliographic references. No code from the DeepMind formalization is imported.
