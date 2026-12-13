# Weakly most-general conjunctive queries over a fixed schema

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25142826.svg)](https://doi.org/10.5281/zenodo.25142826)

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proofs](lean/FixedSchema.lean) · [Exact checks](verification/check.py) · [Assumption audit](AUDIT.md)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Research preprint, 2026

**Problem source:** [JACM author’s full version · §5.5, before Thm. 5.36](https://arxiv.org/html/2206.05080v3#S5.SS5)

## Result

Can the weakly most-general fitting problem stay hard if the relation names stop growing with the input? **Yes.** The existence problem is EXPTIME-complete over one fixed unary/binary schema, for general CQs of arity one and separately for tree CQs. One fixed six-element negative instance suffices.

There is also a stronger, separate promise result. In every produced sample the **same** ordinary tree query fits:

```text
q(x) :- R(x,y), P(y).
```

Finding any fit can therefore be immediate while deciding whether a maximal one exists is still hard. This is *not* a promise that a weakly most-general fit already exists.

The question comes from ten Cate, Dalmau, Funk and Lutz, [Extremal Fitting Problems for Conjunctive Queries](https://doi.org/10.1145/3858670). We use [their full version](https://arxiv.org/abs/2206.05080v3), especially Definition 3.8 and the paragraphs before Theorems 3.39 and 5.36. The authors' general upper bounds are Theorems 3.13 and 5.24. This preprint is independent of the source article.

**Earlier statement.** The [PODS 2023 paper](https://doi.org/10.1145/3584372.3588655), Theorem 5.20(1), already *states* the fixed-schema and ordinary-fit restrictions for tree CQs. We make no priority claim for that statement. The construction in [the earlier extended proof](https://arxiv.org/pdf/2206.05080v2), pp. 37–38, uses position-indexed relations and leaves no ordinary fit on accepting inputs. We address the fixed-schema conjecture as formulated in the later v3, and obtain the simultaneous general/tree result with a fixed negative instance and a fixed ordinary fit. See the [version comparison](AUDIT.md#version-comparison).

## Why it works

Each positive instance stores the current head position as data. The one factor under the head enforces the guessed letter. The negative instance detects either a finite rejection plan or a walk to a marked vertex. Plans have a reverse-map property: a fit mapping into one must admit a map back. Walks have the opposite behaviour: adding two steps gives a tree that is strictly more general. This works even against cyclic and disconnected candidates.

## Reproduce

With Python 3.10+ and Lean 4.33.1, from the repository root:

```sh
python3 verification/check.py
lake update
lake exe cache get
lake env lean -DwarningAsError=true lean/FixedSchema.lean
```

Compare against [expected.txt](verification/expected.txt) and [axioms.txt](verification/axioms.txt). The command above checks the source file directly, not a binary proof artifact. The package pins Mathlib and the Lean toolchain. The preprint can be rebuilt by running pdfLaTeX twice on `paper/main.tex` from its directory.

The formal verification covers the reduction on pointed structures, synchronization, the fixed obstruction, tree witnesses, strictness, the promised ordinary fit, and the final two equivalences. It does not formalize Turing-machine complexity classes, the literature's EXPTIME upper bounds, or the text's bit-cost analysis. The [audit](AUDIT.md) describes the boundary precisely.

## Research disclosure

AI tools assisted mathematical exploration, writing, and Lean formalization and verification. This is an independent preprint, not a peer-reviewed journal publication.

The [independent review](verification/REVIEW.md), [axiom output](verification/independent-axioms.txt), and [exact obstruction check](verification/independent.py) are included.

## Citation and license

Please cite the preprint using [CITATION.cff](CITATION.cff). The accompanying materials are distributed under the [MIT License](LICENSE).
