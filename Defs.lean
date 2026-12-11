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

end BecherBugeaud261209007
