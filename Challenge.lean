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
