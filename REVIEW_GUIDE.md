# Review guide: Normal Numbers and Strict Entropy Deficits Across Arbitrary Base Partitions

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25107335](https://doi.org/10.5281/zenodo.25107335)
- **Source problem:** [arXiv:2612.09007](https://arxiv.org/abs/2612.09007)

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 115 | `2750bdfdea5704fd0405420c8226ee8a421c2c016754d20b7f90d457e2dbf83b` |
| [`Defs.lean`](Defs.lean) | 69 | `1dc40bd5b198cd24212df7a6c12b06913a016b8d5305e5a7ac44abff4e7747e9` |
| [`comparator.json`](comparator.json) | 15 | `d76b2ceee14b615ca9c36618cfee43feb5748131e236f194852a21f6f5ef0bfb` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `BecherBugeaud261209007.main_target`
- **Exported answer/definition(s):** `BecherBugeaud261209007.answer`
- **Permitted axioms:** `Alpoge.EffectiveSubspace.statement`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

@[expose] public section

namespace BecherBugeaud261209007

/-- The `(k + 1)`-th digit `ω_{k+1} ∈ {0, …, b - 1}` of the canonical base-`b` expansion
`ξ = ⌊ξ⌋ + ∑_{m ≥ 1} ω_m / b^m` with infinitely many digits different from `b - 1`
(`arXiv:2612.09007v1`, Section 1). -/
noncomputable def digit (b : ℕ) (ξ : ℝ) (k : ℕ) : ℕ :=
  ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ k * ξ)⌋₊

/-- The set of all blocks of `n` consecutive digits occurring in the base-`b` expansion of `ξ`
(`arXiv:2612.09007v1`, Section 1). -/
noncomputable def blocks (b : ℕ) (ξ : ℝ) (n : ℕ) : Set (Fin n → ℕ) :=
  Set.range (fun j : ℕ => fun i : Fin n => digit b ξ (j + i.1))

/-- The base-`b` complexity function `p(n, ξ, b)`, counting distinct blocks of `n` consecutive
digits in the base-`b` expansion of `ξ` (`arXiv:2612.09007v1`, Section 1). -/
noncomputable def complexity (b : ℕ) (ξ : ℝ) (n : ℕ) : ℕ :=
  (blocks b ξ n).ncard

/-- The base-`b` entropy `E(ξ, b) = lim_{n → ∞} (log_b p(n, ξ, b)) / n` of a real number `ξ`
(`arXiv:2612.09007v1`, Section 1, Definition). -/
noncomputable def entropy (b : ℕ) (ξ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => Real.logb (b : ℝ) (complexity b ξ n : ℝ) / (n : ℝ))

/-- Count of starting indices `j < N` where the block `w` of `k` digits occurs in the base-`b`
expansion of `ξ` (`arXiv:2612.09007v1`, Section 1). -/
noncomputable def blockCount (b : ℕ) (ξ : ℝ) {k : ℕ} (w : Fin k → ℕ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun j => ∀ i : Fin k, digit b ξ (j + i.1) = w i)).card

/-- A real number `ξ` is normal to base `b` if, for every `k ≥ 1`, every block of `k` digits in
`{0, …, b - 1}` occurs in the base-`b` expansion of `ξ` with asymptotic frequency `1 / b^k`
(`arXiv:2612.09007v1`, Section 1). -/
def IsNormalToBase (b : ℕ) (ξ : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → ℕ, (∀ i : Fin k, w i < b) →
    Filter.Tendsto (fun N : ℕ => (blockCount b ξ w N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (b : ℝ) ^ k))

/-- Two integers `r, s ≥ 2` are multiplicatively dependent if there exist positive integers
`m, n ≥ 1` with `r^m = s^n` (`arXiv:2612.09007v1`, Section 1). -/
def MultDependent (r s : ℕ) : Prop :=
  ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ r ^ m = s ^ n

/-- A partition `R ∪ S` of `{b ∈ ℕ | b ≥ 2}` into two disjoint classes such that any two
multiplicatively dependent integers fall in the same class (`arXiv:2612.09007v1`, Problem 2). -/
def IsValidBasePartition (R S : Set ℕ) : Prop :=
  R ∪ S = {b : ℕ | 2 ≤ b} ∧
    Disjoint R S ∧
    ∀ r s : ℕ, 2 ≤ r → 2 ≤ s → MultDependent r s → (r ∈ R ↔ s ∈ R)

/-- Problem 2 (`\label{Pb2}`) of Becher, Bugeaud, and Lew Deveali (`arXiv:2612.09007v1`,
Section 1): for every partition `R ∪ S` of `{b ∈ ℕ | b ≥ 2}` into two classes closed under
multiplicative dependence, there exist uncountably many real numbers which are normal to every
base in `R` and have entropy strictly less than `1` in every base in `S`. -/
def Problem2Statement : Prop :=
  ∀ R S : Set ℕ, IsValidBasePartition R S →
    ¬ ({ξ : ℝ | (∀ r ∈ R, IsNormalToBase r ξ) ∧ (∀ s ∈ S, entropy s ξ < 1)}).Countable

/-- Anchor 1 (`arXiv:2612.09007v1`, Section 1): for every integer `b ≥ 2` and real `ξ`, the
canonical digits `digit b ξ k` lie in `{0, …, b - 1}`, infinitely many differ from `b - 1`, and
`∑_{k ≥ 0} digit b ξ k / b^(k + 1) = Int.fract ξ`. -/
theorem sanity_digit_expansion (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) :
    (∀ k : ℕ, digit b ξ k < b) ∧
      (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ digit b ξ k ≠ b - 1) ∧
      HasSum (fun k : ℕ => (digit b ξ k : ℝ) / (b : ℝ) ^ (k + 1)) (Int.fract ξ) := by
  sorry

/-- Anchor 2 (`arXiv:2612.09007v1`, Section 1, eq. `(1)`): for every `b ≥ 2`, real `ξ`, and
`n, m : ℕ`, `1 ≤ p(n, ξ, b) ≤ b^n` and `p(n + m, ξ, b) ≤ p(n, ξ, b) * p(m, ξ, b)`. -/
theorem sanity_complexity_bounds_and_submult (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (n m : ℕ) :
    1 ≤ complexity b ξ n ∧ complexity b ξ n ≤ b ^ n ∧
      complexity b ξ (n + m) ≤ complexity b ξ n * complexity b ξ m := by
  sorry

/-- Anchor 3 (`arXiv:2612.09007v1`, Section 1): concrete anchors for `ξ = 0` (any base `b ≥ 2`)
and `ξ = 1 / 2` (base `2`): `p(n, 0, b) = 1`, `E(0, b) = 0`, `0` is not normal to base `b`;
`1 / 2 = 0.1000…_2` has `p(n, 1 / 2, 2) = 2` for every `n ≥ 1` and `E(1 / 2, 2) = 0`. -/
theorem sanity_concrete_zero_and_half :
    (∀ b : ℕ, 2 ≤ b → (∀ n : ℕ, complexity b 0 n = 1) ∧ entropy b 0 = 0 ∧ ¬ IsNormalToBase b 0) ∧
      digit 2 (1 / 2 : ℝ) 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → digit 2 (1 / 2 : ℝ) k = 0) ∧
      (∀ n : ℕ, 1 ≤ n → complexity 2 (1 / 2 : ℝ) n = 2) ∧
      entropy 2 (1 / 2 : ℝ) = 0 := by
  sorry

/-- Anchor 4 (`arXiv:2612.09007v1`, Section 1 & Theorem 1): normality to base `b ≥ 2` implies
`E(ξ, b) = 1`; `4` and `8` are multiplicatively dependent whereas `2` and `3` are not; and both
the Akhunzhanov partition `(∅, {b ≥ 2})` and the paper's `b = 2` power partition
`({r ≥ 2} \ {2^n : n ≥ 1}, {2^n : n ≥ 1})` are valid base partitions. -/
theorem sanity_normal_implies_entropy_one_and_partition :
    (∀ b : ℕ, 2 ≤ b → ∀ ξ : ℝ, IsNormalToBase b ξ → entropy b ξ = 1) ∧
      MultDependent 4 8 ∧ ¬ MultDependent 2 3 ∧
      IsValidBasePartition ∅ {b : ℕ | 2 ≤ b} ∧
      IsValidBasePartition
        {r : ℕ | 2 ≤ r ∧ ¬ ∃ n : ℕ, 1 ≤ n ∧ r = 2 ^ n}
        {s : ℕ | ∃ n : ℕ, 1 ≤ n ∧ s = 2 ^ n} := by
  sorry

def answer : Bool := sorry

theorem main_target :
    if answer then Problem2Statement else ¬ Problem2Statement := by
  sorry

end BecherBugeaud261209007
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves BecherBugeaud261209007.Problem2Statement (with answer := true): for every pair of sets R, S of natural numbers satisfying IsValidBasePartition R S (a disjoint partition of {b >= 2} closed under MultDependent), the set {ξ : ℝ | (∀ r ∈ R, IsNormalToBase r ξ) ∧ (∀ s ∈ S, entropy s ξ < 1)} is uncountable. Checked relative to standard Lean axioms (propext, Quot.sound, Classical.choice) plus the formalized statement Alpoge.EffectiveSubspace.statement.
- **Mechanization boundary:** The entire statement BecherBugeaud261209007.Problem2Statement (and main_target with answer := true) across all three partition regimes (S empty, R empty, and both nonempty) is mechanized in Lean, including base-b digit expansions, submultiplicative block complexity and entropy, Weyl's normality criterion, Wiener-algebra contraction, the unrolled step-down transfer operator, S-unit finiteness and lower bounds, the finite-stage Weyl branching theorem, and the 2-adic Cantor-tree assembly. The formalization imports Alpoge.EffectiveSubspace.statement as a formalized axiom in SUnitBounds.lean to supply the p-adic Subspace Theorem (not yet in Mathlib), from which sunit_eq_finite and evertse_sunit_lower_bound are proved. The Research Note's simplified antipodal mass-shift kernel (B >= 10^4) and K_0-uniform determinant-multilinearity refinement are prose-level simplifications of the verified proof.
- **Statement divergences from source paper:** Three transparent alignment notes between the Research Note and the Lean formalization: (1) Both prove the exact same theorem (Problem 2 of arXiv:2612.09007 for every valid base partition R, S with no parameter restrictions); the Research Note records cardinality 2^{aleph_0} explicitly, while Lean establishes uncountability via an explicit injection from ℕ → Bool (uncountable_of_inj_nat_bool). (2) The Research Note presents the streamlined antipodal mass-shift kernel built from a piecewise-linear trapezoid cutoff (B >= 10^4) with a K_0-uniform fixed-step finite-stage lemma proved via determinant column multilinearity and classical Evertse-Schlickewei-Schmidt (2002) and Evertse (1984); the Lean formalization uses the 4-fold boxcar-convolved smooth bump hBump with denominator-normalized transition weights transW (B >= 10^7), proportional-step stages (rho/2) K_0 <= Delta K <= rho K_0 (finite_stage_good_children), and derives sunit_eq_finite and evertse_sunit_lower_bound in SUnitBounds.lean from Alpoge.EffectiveSubspace.statement. (3) For the edge case S = empty, the Research Note invokes Borel's normal number theorem (1909), whereas Solution.lean constructs an explicit unpruned base-4 Cantor tree (problem2_case_S_empty, finite_stage_unpruned) using Weyl's criterion.

## 3. Proof architecture and module map

Defs.lean defines canonical base-b digits, block complexity, entropy, normality, multiplicative dependence, valid base partitions, and Problem2Statement. Basic.lean establishes digit-expansion identities, complexity subadditivity, and Weyl's criterion, while BumpAndWiener.lean builds the 4-fold boxcar-convolved cutoff hBump and proves the λ-independent Wiener contraction bounds. TreeMeasure.lean constructs the pruned base-B tree measure treePmf, proves closed-interval orbit avoidance, and establishes the step-down transfer operator L_op with Neumann truncation (exists_good_path_of_large_Zchar); in parallel, SUnitBounds.lean imports Alpoge.EffectiveSubspace.statement to derive sunit_eq_finite and evertse_sunit_lower_bound. FiniteStage.lean combines these to prove finite_stage_good_children and finite_stage_unpruned, and Solution.lean assembles the delayed 2-adic Cantor tree across all three partition cases to prove problem2_proved and main_target.

Total Lean source: **8 modules** (**11,040 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Basic.lean`](Basic.lean) | 1343 | 1. Digit, complexity, and exponential basics — `digit_lt` (L21), `fract_step` (L30), `fract_partial_sum` (L52), `blocks_finite` (L81), `complexity_pos` (L84), `complexity_submult` (L89), +33 more |
| [`BumpAndWiener.lean`](BumpAndWiener.lean) | 2095 | 1. Sinc function and moving-average boxcar convolution — `sinc` (L21), `sinc_zero` (L24), `abs_sinc_le_one` (L26), `abs_sinc_le_inv` (L33), `integral_e_neg_Icc` (L38), `avg` (L78), +68 more |
| [`Challenge.lean`](Challenge.lean) | 115 | `digit` (L17), `blocks` (L22), `complexity` (L27), `entropy` (L32), `blockCount` (L38), `IsNormalToBase` (L44), +9 more |
| [`Defs.lean`](Defs.lean) | 69 | `digit` (L17), `blocks` (L22), `complexity` (L27), `entropy` (L32), `blockCount` (L38), `IsNormalToBase` (L44), +3 more |
| [`FiniteStage.lean`](FiniteStage.lean) | 1910 | 1. Basic exponential / logb / interval-perturbation helpers — `rpow_logb_nat` (L15), `nat_pow_le_of_ceil_logb` (L22), `nat_pow_lt_div_of_lt_ceil_sub` (L33), `weyl_interval_perturbation` (L53), `L2_expand_discrete` (L170), `multIndep_pow_eq_imp_eq` (L291), +6 more |
| [`SUnitBounds.lean`](SUnitBounds.lean) | 2072 | 1. Places of `ℚ` and `T`-units — `IsTUnit` (L22), `infinitePlace_rat_mult_eq_one` (L27), `infinitePlace_rat_subsingleton` (L35), `infinitePlace_rat_nonempty` (L49), `infinitePlace_rat_apply` (L56), `prod_infinitePlace_rat` (L59), +39 more |
| [`Solution.lean`](Solution.lean) | 1240 | 1. Cantor Tree, Uncountability, 2-adic Valuation & AP Survival Helpers — `uncountable_of_inj_nat_bool` (L17), `cantorLimit` (L33), `cantorLimit_mem_and_inj` (L36), `v2` (L84), `v2_ap` (L89), `treePmf_congr` (L109), +8 more |
| [`TreeMeasure.lean`](TreeMeasure.lean) | 2196 | 1. Scale parameters `Q_k`, `λ_k`, transition kernel `w_k`, and Lemma 2.2 — `Qscale` (L16), `lamScale` (L20), `Qscale_le` (L23), `Qscale_pos` (L27), `lt_mul_Qscale` (L31), `lamScale_bounds` (L37), +65 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=8 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install mpmath numpy`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).

## 5. Trust base and axioms

**Trusted:**
- The Lean `4` kernel.
- Mathlib and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

This formalization uses Lean's standard axioms plus the following explicitly declared external axioms: `Alpoge.EffectiveSubspace.statement`. There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms BecherBugeaud261209007.main_target'
```
