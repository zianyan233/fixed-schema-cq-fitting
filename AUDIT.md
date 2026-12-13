# Scope and adversarial checks

## The target is an existence decision

Unless a different version is identified explicitly, theorem numbers refer to the [authors' public full version, v3](https://arxiv.org/pdf/2206.05080v3), not a claim that the publisher's typeset edition uses identical numbering.

* §2.1: each answer variable is safe; a data example has a distinguished active tuple; evaluation is by a pointed homomorphism. Size is measured by facts. If an input collection is regarded as a set, deleting repeated examples changes neither fitting nor extremality.
* Definition 3.8: weak means maximal in containment order, **not** greatest among all fits. The discussion before Proposition 5.22 makes the comparison for tree CQs relative to the tree class. The solution uses different comparison classes, with a common witness that works in both.
* §5: a tree CQ is unary with connected acyclic incidence graph, not necessarily directed away from the answer. Inverse traversals of a binary predicate are permitted. The construction uses no extra relation for inverse edges.
* Before Theorem 5.36: the fixed-schema question concerns the simultaneous hardness lower bound. The distinct ordinary-fit promise follows the discussion before Theorem 3.39. Read literally, promising an already weakly most-general fitting tree CQ gives the answer to the tree existence question for free. No new hardness of that tautological decision is claimed.
* Theorems 3.13 and 5.24 provide membership in EXPTIME. Hardness for fixed arity one also implies hardness when arity is part of the input. It does not imply hardness for Boolean CQs or for every schema.

## Version comparison

* [PODS 2023](https://doi.org/10.1145/3584372.3588655), p. 97, Theorem 5.20(1) and the paragraph following it: the tree-CQ existence lower bound is stated with a fixed schema and arity and with an ordinary fitting CQ promised. The authors refer to a shared proof with Theorem 3.24. The discussion before that theorem on p. 94 explicitly excludes the ordinary-fit promise. We do **not** claim to be the first to state these restrictions or to have resolved a question about verification of an input query.
* [Extended version v2](https://arxiv.org/pdf/2206.05080v2), Theorem D.14, p. 37: the binary symbols for left and right moves are indexed by state, letter and tape position, with position ranging from 1 to the space bound. Fixing the machine alone does not fix the schema. On p. 38, the accepting branch builds a pointed homomorphism from the product of positives into the negative. Any query true on every positive maps to the product by taking the tuple of its witnesses, hence maps to the negative too. The displayed reduction therefore fails to supply the two restrictions, without implying that either restriction is false.
* [Full version v3](https://arxiv.org/pdf/2206.05080v3), before Theorem 5.36: fixed-schema hardness is explicitly conjectured. This is the statement addressed here. The proof simultaneously covers both query classes using a single fixed negative, and a fixed ordinary fitting tree CQ works even when there is no weakly most-general fit.
* This source comparison concerns the cited constructions, not all possible prior work or a claim of novelty by exhaustive search. It does not import the conference version’s claims about other decision problems.

## Crosswalk from the paper to the proof

All line numbers below are for [FixedSchema.lean](lean/FixedSchema.lean).

| Step | Lines | Adversarial check |
|---|---:|---|
| Canonical semantics | 19–89 | The map direction is contravariant: a putative more general fit Y must map **to** D. General candidates need not be connected or acyclic. |
| Fixed negative | 101–247 | Only the answer must have colour (0,0). Star is allowed at other vertices. Stop forces star. Every R-edge preserves its bit, even when traversed backwards. |
| Plan construction | 257–467 | Paths are indexed by lists of branch directions, so two different children are fresh even if their derivations coincide. Branch letters may differ. Every plan is finite and safe. |
| Reflection | 478–546 | The reverse map is constructed on entire subtrees. No injectivity of the given map, determinism of the arbitrary candidate, or core hypothesis is used. |
| Strict improvement | 555–674 | Add a reversal and a return, not two forward edges. The new tree maps to the old fit. A reverse map would send a k-step walk to a marked vertex at distance k+2. The root being unmarked rules out k=0. |
| Positive examples | 687–768 | The machine alphabet fixes the signature. The head index is carried by a vertex; changing the index type I does not change Label A. Each positive vertex is active by R or P; all six negative vertices have R-loops. |
| Synchronization | 771–815 | The head factor alone forces the read symbol. The update rewrites only that cell. Every old edge from a synchronized tuple stays synchronized, with arbitrary new bits. R does **not** have to preserve synchronization, since R never enters Bad. |
| Cardinalities | 817–825 | For s cells the carrier of one positive has size 2 times the number of states times s times the alphabet size. The negative carrier has size six. |
| Both branches | 838–900 | With finite rejection there is a tree maximal against *all* pointed fits. Without finite rejection each fit is strictly improved by a tree fit. Neither implication relies on nonexistence of a fit. |
| Extra promise | 902–913 | A two-vertex tree is obtained by one actual R-step from the all-zero start bits to an all-one tuple, with a marked end. Thus the chosen orientation is forward and the fixed syntax is exactly the displayed query. |

The guard cannot be omitted: at the root, a single direction-zero existential edge into a rejecting leaf blocks the required negative colour but is not a binary rejection proof. The machine starts universally, hence the product is guarded, and every positive fit inherits this property. The test script also checks this failure without the guard.

## Formalization boundary

The formal query order is stated using pointed homomorphisms. To recover ordinary containment, test the larger query on the smaller query's own canonical database; the other implication is composition. The carrier in the unrestricted class can include isolated non-answer variables. Removing such variables is harmless: any map from the remaining carrier extends by sending them to the distinguished point. In fact the two branches quantify over a wider domain of pointed structures than required. The positive witness and strict improvement always have active answers, and their carriers have no isolated unused variables.

The formal tree predicate requires one directed fact at most per unordered pair, no loops and a natural depth with root depth zero, unit changes, and a unique lower neighbour for each nonroot. Descent reaches the root. A cycle would give two lower neighbours at a deepest vertex. Conversely a rooted tree has these ranks. Subdividing binary facts and attaching unary leaves gives exactly incidence trees on this schema. No syntax-to-graph complexity library or external assumption is installed in the proof file.

For a fixed machine, g letters and s cells, a structure on t vertices has at most F(t) = (4g+1)t² + 2t facts. Total output is at most sF(2|Q|sg)+F(6). A RAM can enumerate ground fact slots, using O(log(2+s))-bit indices and fixed control tables. Tape initialization is polynomial. Fully delimited encoding including the roots uses O(s³ log(2+s)) bits. Neither the possibly exponential product nor a finite rejection tree is materialized in the reduction.

The formal source predicate is **finite rejection**, not merely failure of finite acceptance for a machine that can loop. The reduction to EXPTIME selects a fixed halting decider, where finite rejection and nonacceptance coincide by induction on remaining depth. The underlying alternation theorem and the two general upper bounds are cited results, not Lean axioms. The polynomial construction, circuit-independent encoding count and syntactic correspondence are justified on paper. The proof does not purport to give a formalized complexity-class library.

## Independent finite tests

* Every guarded two-point interpretation after identifying machine labels that have exactly the same effect on both negative admissibility and the rejection rules: 65,536 patterns. All six images of the nonroot are tried as needed; 57,856 patterns do not map to the negative.
* All 510 orientations of paths of lengths 1 through 8. Exact homomorphisms in both directions test strictness.
* 512 binary two-cell transition tables, including cyclic tests. For each table, check the outgoing edges in the actual positive factors against synchronized steps and compare least finite rejection to the complement of a directly computed greatest safety fixed point. Across 65,536 checked state/bit combinations and 2,048 initial words there are 328 initial finite rejections and 1,720 without a finite rejection.
* Duplicate every vertex of one universal-over-existential plan. Test all 65,536 fact subsets of the resulting two-copy graph. A projection to the plan is explicit. Enumerate the 3⁷ possible nonroot old colours, apply exact downward closure, then independently test for the reverse map. There are 11,388 reflected cases.

These are reproducible regression checks, not extrapolations. All 15 formal axiom reports use subsets of the three standard axioms. The accompanying log records the direct proof-file elaboration; a fresh replay need not have the same running time.
