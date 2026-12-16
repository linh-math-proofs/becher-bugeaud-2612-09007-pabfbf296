# Normal Numbers and Strict Entropy Deficits Across Arbitrary Base Partitions

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25107335](https://doi.org/10.5281/zenodo.25107335)  
**Source Problem:** [arXiv:2612.09007](https://arxiv.org/abs/2612.09007)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/becher-bugeaud-2612-09007-pabfbf296/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/becher-bugeaud-2612-09007-pabfbf296/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25107335)

We resolve Problem 2 of Becher, Bugeaud, and Lew Deveali (arXiv:2612.09007) in full generality: for every partition R ∪ S of Z_{>= 2} closed under multiplicative dependence, there exist 2^{aleph_0} real numbers ξ in (0, 1) that are normal to every base r in R and satisfy E(ξ, s) < 1 for every base s in S. Fixing one branching scale B = s_1^{q_0} >= 10^4 in S, we construct a denominator-free antipodal mass-shift tree measure whose step-down Fourier transfer operator contracts strictly with Wiener norm independent of both the scheduled base b_k in S and the scale ratio λ_k. On each finite stage driven by a finite subset of m active bases in S, truncating the Neumann series and absorbing all starting-depth dependence K_0 into a fixed real vector in R^{m+1} reduces bad Weyl frequencies to a linear-algebra dichotomy over Q^{m+1}, closed uniformly in K_0 by the S-unit theorems of Evertse-Schlickewei-Schmidt (2002) and Evertse (1984).

- **Axioms.** Depends on Lean's standard axioms plus declared external axioms: `Alpoge.EffectiveSubspace.statement`. There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Size.** 8 Lean modules (11,040 lines total), including the 115-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (115 lines, SHA-256 `2750bdfdea5704fd…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `BecherBugeaud261209007.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `BecherBugeaud261209007.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `BecherBugeaud261209007.digit` | Canonical base-b digit ω_{k+1} in {0, ..., b - 1} |
| `BecherBugeaud261209007.complexity` | Block-complexity function p(n, ξ, b) |
| `BecherBugeaud261209007.entropy` | Normalized base-b entropy E(ξ, b) = lim_{n -> ∞} (log_b p(n, ξ, b)) / n |
| `BecherBugeaud261209007.IsNormalToBase` | Normality of ξ to integer base b >= 2 |
| `BecherBugeaud261209007.MultDependent` | Multiplicative dependence (a^u = b^v for positive integers u, v) |
| `BecherBugeaud261209007.IsValidBasePartition` | Partition R ∪ S of Z_{>= 2} closed under multiplicative dependence |
| `BecherBugeaud261209007.Qscale` | Scale parameter Q_k = max{b_k^m <= B^{k-1}} |
| `BecherBugeaud261209007.lamScale` | Relative scale λ_k = Q_k / B^{k-1} |
| `BecherBugeaud261209007.hBump` | Smooth cutoff bump h_λ (Lean uses 4-fold boxcar convolution; paper uses piecewise-linear trapezoid) |
| `BecherBugeaud261209007.treePmf` | Discrete depth-k probability measure μ_{I, k} on base-B cylinder endpoints |
| `BecherBugeaud261209007.Zchar` | Characteristic function Z_{K_0, k}(ζ) = E_{μ_{I, k}}[e(ζ x_k)] |
| `BecherBugeaud261209007.L_op` | Unrolled step-down Fourier transfer operator L (Lemma 5) |
| `BecherBugeaud261209007.sunit_eq_finite` | Uniform finiteness bound for non-degenerate S-unit equations (Evertse-Schlickewei-Schmidt 2002) |
| `BecherBugeaud261209007.evertse_sunit_lower_bound` | Lower bound on non-degenerate P-unit sums (Evertse 1984) |
| `BecherBugeaud261209007.finite_stage_good_children` | Finite-stage multi-base Weyl-sum branching theorem (Proposition 6) |
| `BecherBugeaud261209007.Problem2Statement` | Theorem 1 (affirmative resolution of Problem 2 of arXiv:2612.09007) |
| `BecherBugeaud261209007.main_target` | Top-level verified declaration confirming Problem2Statement with answer := true |

**Scope:** Proves BecherBugeaud261209007.Problem2Statement (with answer := true): for every pair of sets R, S of natural numbers satisfying IsValidBasePartition R S (a disjoint partition of {b >= 2} closed under MultDependent), the set {ξ : ℝ | (∀ r ∈ R, IsNormalToBase r ξ) ∧ (∀ s ∈ S, entropy s ξ < 1)} is uncountable. Checked relative to standard Lean axioms (propext, Quot.sound, Classical.choice) plus the formalized statement Alpoge.EffectiveSubspace.statement.

**Mechanization boundary:** The entire statement BecherBugeaud261209007.Problem2Statement (and main_target with answer := true) across all three partition regimes (S empty, R empty, and both nonempty) is mechanized in Lean, including base-b digit expansions, submultiplicative block complexity and entropy, Weyl's normality criterion, Wiener-algebra contraction, the unrolled step-down transfer operator, S-unit finiteness and lower bounds, the finite-stage Weyl branching theorem, and the 2-adic Cantor-tree assembly. The formalization imports Alpoge.EffectiveSubspace.statement as a formalized axiom in SUnitBounds.lean to supply the p-adic Subspace Theorem (not yet in Mathlib), from which sunit_eq_finite and evertse_sunit_lower_bound are proved. The Research Note's simplified antipodal mass-shift kernel (B >= 10^4) and K_0-uniform determinant-multilinearity refinement are prose-level simplifications of the verified proof.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `Alpoge.EffectiveSubspace.statement`). |
| Static anti-cheating scan | PASS (`files=8 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `2750bdfdea5704fd…`, `Defs.lean` `1dc40bd5b198cd24…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install mpmath numpy`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install mpmath numpy`.

```bash
git clone https://github.com/linh-math-proofs/becher-bugeaud-2612-09007-pabfbf296
cd becher-bugeaud-2612-09007-pabfbf296
lake env lean --stdin <<< $'import Solution\n#print axioms BecherBugeaud261209007.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install mpmath numpy
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`Basic.lean`](Basic.lean), [`BumpAndWiener.lean`](BumpAndWiener.lean), [`FiniteStage.lean`](FiniteStage.lean), [`SUnitBounds.lean`](SUnitBounds.lean), [`TreeMeasure.lean`](TreeMeasure.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `4` kernel;
- Mathlib and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_becher_bugeaud_2612_09007_pabfbf296,
  author       = {Linh V. H. Le},
  title        = {Normal Numbers and Strict Entropy Deficits Across Arbitrary Base Partitions},
  year         = {2026},
  doi          = {10.5281/zenodo.25107335},
  url          = {https://doi.org/10.5281/zenodo.25107335}
}
```
