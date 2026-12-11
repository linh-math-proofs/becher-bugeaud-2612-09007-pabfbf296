module

public import TreeMeasure
public import SUnitBounds

@[expose] public section

namespace BecherBugeaud261209007

open Filter Topology NumberField
open scoped BigOperators

/-! ### 1. Basic exponential / logb / interval-perturbation helpers -/

lemma rpow_logb_nat {B r : ℕ} (hB : 2 ≤ B) (hr : 2 ≤ r) (x : ℝ) :
    (r : ℝ) ^ (x * Real.logb (r : ℝ) (B : ℝ)) = (B : ℝ) ^ x := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hB0 : (0 : ℝ) < (B : ℝ) := by positivity
  rw [mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ (r : ℝ)),
    Real.rpow_logb (by positivity) hr1.ne' hB0]

lemma nat_pow_le_of_ceil_logb {B r : ℕ} (hB : 2 ≤ B) (hr : 2 ≤ r) (K₀ : ℕ) :
    (B : ℝ) ^ K₀ ≤ (r : ℝ) ^ (⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hle : (K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ) ≤ (⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  calc (B : ℝ) ^ K₀ = (B : ℝ) ^ (K₀ : ℝ) := (Real.rpow_natCast _ _).symm
    _ = (r : ℝ) ^ ((K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)) := (rpow_logb_nat hB hr (K₀ : ℝ)).symm
    _ ≤ (r : ℝ) ^ ((⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1 hle
    _ = (r : ℝ) ^ (⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊) := Real.rpow_natCast _ _

lemma nat_pow_lt_div_of_lt_ceil_sub {B r : ℕ} (hB : 2 ≤ B) (hr : 2 ≤ r) (K D_top n : ℕ)
    (hn : n + D_top < ⌈(K : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊) :
    (r : ℝ) ^ n < (B : ℝ) ^ K / (2 : ℝ) ^ D_top := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hlt : ((n + D_top : ℕ) : ℝ) < (K : ℝ) * Real.logb (r : ℝ) (B : ℝ) := Nat.lt_ceil.mp hn
  have hpow : (r : ℝ) ^ (n + D_top) < (B : ℝ) ^ K := by
    calc (r : ℝ) ^ (n + D_top) = (r : ℝ) ^ ((n + D_top : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ < (r : ℝ) ^ ((K : ℝ) * Real.logb (r : ℝ) (B : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hr1 hlt
      _ = (B : ℝ) ^ (K : ℝ) := rpow_logb_nat hB hr (K : ℝ)
      _ = (B : ℝ) ^ K := Real.rpow_natCast _ _
  have h2le : (2 : ℝ) ^ D_top ≤ (r : ℝ) ^ D_top :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr) D_top
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ D_top)]
  calc (r : ℝ) ^ n * (2 : ℝ) ^ D_top ≤ (r : ℝ) ^ n * (r : ℝ) ^ D_top :=
        mul_le_mul_of_nonneg_left h2le (by positivity)
    _ = (r : ℝ) ^ (n + D_top) := (pow_add _ _ _).symm
    _ < (B : ℝ) ^ K := hpow

/-- Interval perturbation bound: a small Weyl average on `[A_r, B_r - D_top)` at `x_m` implies
a small Weyl average on the full block `[A_r, B_r)` at every `x` within `B^{-K}` of `x_m`. -/
lemma weyl_interval_perturbation {B r t K₀ ΔK D_top : ℕ} (hB : 2 ≤ B) (hr : 2 ≤ r)
    {ε : ℝ} {x_m x : ℝ} (hdist : |x - x_m| ≤ 1 / (B : ℝ) ^ (K₀ + ΔK))
    (hL_ge : 2 * D_top + 1 ≤ ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
        ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊)
    (hD_pert : 2 * Real.pi * (t : ℝ) / (2 : ℝ) ^ D_top ≤ ε / 4)
    (hD_tail : (D_top : ℝ) /
        ((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
          ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) ≤ ε / 4)
    (hmain : ‖∑ u ∈ Finset.range
        ((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
          ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊) - D_top),
        e ((t : ℝ) * (r : ℝ) ^ (⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ + u) * x_m)‖ /
        ((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
          ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) < ε / 2) :
    ‖(∑ n ∈ Finset.Ico ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
        ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊,
      e ((t : ℝ) * (r : ℝ) ^ n * x)) /
      (((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
        ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) : ℂ)‖ < ε := by
  set A_r := ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
  set B_r := ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
  set L'_r := B_r - A_r
  set L''_r := L'_r - D_top
  have hlog_pos : 0 ≤ Real.logb (r : ℝ) (B : ℝ) :=
    Real.logb_nonneg (by exact_mod_cast (by omega : 1 < r)) (by exact_mod_cast (by omega : 1 ≤ B))
  have hAB : A_r ≤ B_r := Nat.ceil_mono (by
    have hK : (K₀ : ℝ) ≤ ((K₀ + ΔK : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K₀ ΔK
    exact mul_le_mul_of_nonneg_right hK hlog_pos)
  have hL'_pos : (0 : ℝ) < (L'_r : ℝ) := by exact_mod_cast (by omega : 0 < L'_r)
  have hsplit : ∑ n ∈ Finset.Ico A_r B_r, e ((t : ℝ) * (r : ℝ) ^ n * x) =
      (∑ n ∈ Finset.Ico A_r (A_r + L''_r), e ((t : ℝ) * (r : ℝ) ^ n * x)) +
      (∑ n ∈ Finset.Ico (A_r + L''_r) B_r, e ((t : ℝ) * (r : ℝ) ^ n * x)) := by
    have h1 : A_r ≤ A_r + L''_r := Nat.le_add_right _ _
    have h2 : A_r + L''_r ≤ B_r := by omega
    exact (Finset.sum_Ico_consecutive _ h1 h2).symm
  have hshift : ∀ y : ℝ, ∑ n ∈ Finset.Ico A_r (A_r + L''_r), e ((t : ℝ) * (r : ℝ) ^ n * y) =
      ∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * y) := by
    intro y
    refine Finset.sum_bij (fun n _ => n - A_r) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ico] at hn₁ hn₂; omega
    · intro u hu; rw [Finset.mem_range] at hu
      exact ⟨A_r + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel_left _ _⟩
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Nat.add_sub_of_le hn.1]
  have hpert_sum : ‖(∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)) -
      (∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m))‖ ≤
      (L''_r : ℝ) * (ε / 4) := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ u ∈ Finset.range L''_r,
            (e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x) - e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m))‖
        ≤ ∑ u ∈ Finset.range L''_r,
            ‖e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x) - e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _u ∈ Finset.range L''_r, (ε / 4) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu' : u < L''_r := Finset.mem_range.mp hu
          have hlt : (A_r + u) + D_top < B_r := by omega
          have hrn := nat_pow_lt_div_of_lt_ceil_sub hB hr (K₀ + ΔK) D_top (A_r + u) hlt
          have hdiff := norm_e_sub_le ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)
            ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)
          have hsub_eq : |(t : ℝ) * (r : ℝ) ^ (A_r + u) * x - (t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m| =
              (t : ℝ) * (r : ℝ) ^ (A_r + u) * |x - x_m| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
          rw [hsub_eq] at hdiff
          have hBK_pos : (0 : ℝ) < (B : ℝ) ^ (K₀ + ΔK) := by positivity
          have hprod : (r : ℝ) ^ (A_r + u) * |x - x_m| ≤ 1 / (2 : ℝ) ^ D_top := by
            calc (r : ℝ) ^ (A_r + u) * |x - x_m|
                ≤ ((B : ℝ) ^ (K₀ + ΔK) / (2 : ℝ) ^ D_top) * (1 / (B : ℝ) ^ (K₀ + ΔK)) :=
                  mul_le_mul hrn.le hdist (abs_nonneg _) (by positivity)
              _ = 1 / (2 : ℝ) ^ D_top := by field_simp [hBK_pos.ne']
          calc ‖e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x) - e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)‖
              ≤ 2 * Real.pi * ((t : ℝ) * ((r : ℝ) ^ (A_r + u) * |x - x_m|)) := by linarith
            _ ≤ 2 * Real.pi * ((t : ℝ) * (1 / (2 : ℝ) ^ D_top)) := by
                gcongr
            _ = 2 * Real.pi * (t : ℝ) / (2 : ℝ) ^ D_top := by ring
            _ ≤ ε / 4 := hD_pert
      _ = (L''_r : ℝ) * (ε / 4) := by simp [nsmul_eq_mul]
  have htail_sum : ‖∑ n ∈ Finset.Ico (A_r + L''_r) B_r, e ((t : ℝ) * (r : ℝ) ^ n * x)‖ ≤ (D_top : ℝ) := by
    calc ‖∑ n ∈ Finset.Ico (A_r + L''_r) B_r, e ((t : ℝ) * (r : ℝ) ^ n * x)‖
        ≤ ∑ n ∈ Finset.Ico (A_r + L''_r) B_r, ‖e ((t : ℝ) * (r : ℝ) ^ n * x)‖ := norm_sum_le _ _
      _ = ((Finset.Ico (A_r + L''_r) B_r).card : ℝ) := by simp [norm_e]
      _ = (D_top : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (by omega : B_r - (A_r + L''_r) = D_top)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL'_pos.le, hsplit, hshift x]
  have htri1 : ‖(∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)) +
      (∑ n ∈ Finset.Ico (A_r + L''_r) B_r, e ((t : ℝ) * (r : ℝ) ^ n * x))‖ ≤
      ‖∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)‖ +
      ‖(∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)) -
        (∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m))‖ +
      ‖∑ n ∈ Finset.Ico (A_r + L''_r) B_r, e ((t : ℝ) * (r : ℝ) ^ n * x)‖ := by
    have h1 := norm_add_le (∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x))
      (∑ n ∈ Finset.Ico (A_r + L''_r) B_r, e ((t : ℝ) * (r : ℝ) ^ n * x))
    have h2 : ‖∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)‖ ≤
        ‖∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)‖ +
        ‖(∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)) -
          (∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m))‖ := by
      have := norm_add_le (∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m))
        ((∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x)) -
          (∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)))
      simpa using this
    linarith
  have hL''_le : (L''_r : ℝ) ≤ (L'_r : ℝ) := by exact_mod_cast (Nat.sub_le L'_r D_top)
  have hε_nn : 0 ≤ ε := by
    have : 0 ≤ (D_top : ℝ) / (L'_r : ℝ) := by positivity
    linarith
  have hpert_div : ((L''_r : ℝ) * (ε / 4)) / (L'_r : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hL'_pos]
    nlinarith
  have hdiv : (‖∑ u ∈ Finset.range L''_r, e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x_m)‖ +
      ((L''_r : ℝ) * (ε / 4)) + (D_top : ℝ)) / (L'_r : ℝ) < ε := by
    rw [add_div, add_div]
    linarith
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hL'_pos.le) hdiv

/-! ### 2. Discrete `L²` Weyl-sum expansion -/

/-- For any probability weights `w` on `Finset.range N` and points `x`, the `L²` expectation of
the Weyl sum `∑_{u < L''} e(t r^{A_r+u} x_m)` is bounded by `L'' + 2 ∑_{u₂ < u₁ < L''} ‖Z(t(r^{A_r+u₁} - r^{A_r+u₂}))‖`. -/
lemma L2_expand_discrete {N : ℕ} {w : ℕ → ℝ} (hw_sum : ∑ m ∈ Finset.range N, w m = 1)
    (x : ℕ → ℝ) (r t A_r L'' : ℕ) :
    let S : ℕ → ℂ := fun m => ∑ u ∈ Finset.range L'', e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x m)
    let Z : ℤ → ℂ := fun ζ => ∑ m ∈ Finset.range N, (w m : ℂ) * e ((ζ : ℝ) * x m)
    ∑ m ∈ Finset.range N, w m * ‖S m‖ ^ 2 ≤
      (L'' : ℝ) + 2 * ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range u₁,
        ‖Z ((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)))‖ := by
  dsimp only
  set S : ℕ → ℂ := fun m => ∑ u ∈ Finset.range L'', e ((t : ℝ) * (r : ℝ) ^ (A_r + u) * x m)
  set Z : ℤ → ℂ := fun ζ => ∑ m ∈ Finset.range N, (w m : ℂ) * e ((ζ : ℝ) * x m)
  have hnorm_sq : ∀ m : ℕ, (‖S m‖ ^ 2 : ℝ) =
      (∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range L'',
        e (((((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)) : ℤ) : ℝ)) * x m)).re := by
    intro m
    have h1 : (‖S m‖ ^ 2 : ℝ) = (S m * starRingEnd ℂ (S m)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1]
    congr 1
    dsimp [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    rw [← Complex.star_def, star_e, ← e_add]
    congr 1; push_cast; ring
  have hexpand : ∑ m ∈ Finset.range N, w m * ‖S m‖ ^ 2 =
      ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range L'',
        (Z ((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)))).re := by
    have hstep : ∀ m : ℕ, w m * ‖S m‖ ^ 2 =
        ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range L'',
          ((w m : ℂ) * e (((((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)) : ℤ) : ℝ)) * x m)).re := by
      intro m
      rw [hnorm_sq m, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      simp [Complex.mul_re]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    dsimp [Z]; rw [Complex.re_sum]
  rw [hexpand]
  have hZ0 : (Z 0).re = 1 := by
    dsimp [Z]
    simp only [Int.cast_zero, zero_mul, e_zero, mul_one, Complex.re_sum, Complex.ofReal_re]
    exact hw_sum
  have hZneg : ∀ ζ : ℤ, (Z (-ζ)).re = (Z ζ).re := by
    intro ζ
    have hconj : Z (-ζ) = star (Z ζ) := by
      dsimp [Z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_e]
      congr 1; push_cast; ring
    rw [hconj]; simp
  -- Split `∑ u₁ < L'', ∑ u₂ < L''` into `u₂ < u₁`, `u₂ = u₁`, and `u₁ < u₂`!
  have hsplit : ∀ f : ℕ → ℕ → ℝ, (∀ u₁ u₂, f u₁ u₂ = f u₂ u₁) →
      ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range L'', f u₁ u₂ =
        (∑ u ∈ Finset.range L'', f u u) + 2 * ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range u₁, f u₁ u₂ := by
    intro f hsym
    have hrow : ∀ u₁ ∈ Finset.range L'',
        ∑ u₂ ∈ Finset.range L'', f u₁ u₂ =
          (∑ u₂ ∈ Finset.range u₁, f u₁ u₂) + f u₁ u₁ +
          (∑ u₂ ∈ Finset.Ioo u₁ L'', f u₁ u₂) := by
      intro u₁ hu₁
      have hu₁' : u₁ < L'' := Finset.mem_range.mp hu₁
      have h1 : Finset.range L'' = Finset.range u₁ ∪ Finset.Ico u₁ L'' := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range u₁) (Finset.Ico u₁ L'') := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      have h2 : Finset.Ico u₁ L'' = insert u₁ (Finset.Ioo u₁ L'') := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
      have hnot : u₁ ∉ Finset.Ioo u₁ L'' := by simp
      rw [h1, Finset.sum_union hd1, h2, Finset.sum_insert hnot]; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hupper : ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.Ioo u₁ L'', f u₁ u₂ =
        ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range u₁, f u₁ u₂ := by
      have hL : ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.Ioo u₁ L'', f u₁ u₂ =
          ∑ p ∈ (Finset.range L'' ×ˢ Finset.range L'').filter (fun p => p.1 < p.2), f p.1 p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u₂; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_range]; omega
      have hR : ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range u₁, f u₁ u₂ =
          ∑ p ∈ (Finset.range L'' ×ˢ Finset.range L'').filter (fun p => p.2 < p.1), f p.1 p.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
        have hu₁' : u₁ < L'' := Finset.mem_range.mp hu₁
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u₂; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
      · rintro ⟨a, b⟩ hab; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact ⟨(b, a), by simp [hab.1.1, hab.1.2, hab.2], rfl⟩
      · intro p _; exact hsym p.1 p.2
    rw [hupper]; ring
  let f : ℕ → ℕ → ℝ := fun u₁ u₂ => (Z ((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)))).re
  have hsym : ∀ u₁ u₂, f u₁ u₂ = f u₂ u₁ := by
    intro u₁ u₂; dsimp [f]
    have hneg : (t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)) =
        -((t : ℤ) * ((r ^ (A_r + u₂) : ℤ) - (r ^ (A_r + u₁) : ℤ))) := by ring
    rw [hneg, hZneg]
  change ∑ u₁ ∈ Finset.range L'', ∑ u₂ ∈ Finset.range L'', f u₁ u₂ ≤ _
  rw [hsplit f hsym]
  have hdiag : ∑ u ∈ Finset.range L'', f u u = (L'' : ℝ) := by
    have : ∀ u : ℕ, f u u = 1 := fun u => by dsimp [f]; rw [sub_self, mul_zero, hZ0]
    simp [this]
  rw [hdiag]
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => Complex.re_le_norm _

/-! ### 3. Multiplicative independence & Subcase A / Subcase B `T`-unit bounds -/

lemma multIndep_pow_eq_imp_eq {r g : ℕ} (hr : 2 ≤ r) (hg : 2 ≤ g) (hind : ¬ MultDependent r g)
    {q₁ q₂ u₁ u₁' : ℕ} (heq : g ^ q₁ * r ^ u₁' = g ^ q₂ * r ^ u₁) : u₁ = u₁' := by
  by_contra hne
  wlog hlt : u₁ < u₁' generalizing q₁ q₂ u₁ u₁'
  · exact this heq.symm (by omega) (by omega)
  have hr_pos : 0 < r ^ u₁ := by positivity
  have hg_pos : 0 < g ^ q₂ := by positivity
  by_cases hq : q₁ < q₂
  · have heq2 : r ^ (u₁' - u₁) = g ^ (q₂ - q₁) := by
      have h1 : g ^ q₁ * r ^ u₁ * r ^ (u₁' - u₁) = g ^ q₁ * r ^ u₁ * g ^ (q₂ - q₁) := by
        calc g ^ q₁ * r ^ u₁ * r ^ (u₁' - u₁)
            = g ^ q₁ * (r ^ u₁ * r ^ (u₁' - u₁)) := by ring
          _ = g ^ q₁ * r ^ u₁' := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
          _ = g ^ q₂ * r ^ u₁ := heq
          _ = (g ^ q₁ * g ^ (q₂ - q₁)) * r ^ u₁ := by rw [← pow_add, Nat.add_sub_of_le hq.le]
          _ = g ^ q₁ * r ^ u₁ * g ^ (q₂ - q₁) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ q₁ * r ^ u₁) h1
    exact hind ⟨u₁' - u₁, q₂ - q₁, by omega, by omega, heq2⟩
  · have hqle : q₂ ≤ q₁ := by omega
    have h1 : g ^ q₂ * r ^ u₁ * (g ^ (q₁ - q₂) * r ^ (u₁' - u₁)) = g ^ q₂ * r ^ u₁ * 1 := by
      calc g ^ q₂ * r ^ u₁ * (g ^ (q₁ - q₂) * r ^ (u₁' - u₁))
          = (g ^ q₂ * g ^ (q₁ - q₂)) * (r ^ u₁ * r ^ (u₁' - u₁)) := by ring
        _ = g ^ q₁ * r ^ u₁' := by rw [← pow_add, Nat.add_sub_of_le hqle, ← pow_add, Nat.add_sub_of_le hlt.le]
        _ = g ^ q₂ * r ^ u₁ * 1 := by rw [heq, mul_one]
    have hprod1 : g ^ (q₁ - q₂) * r ^ (u₁' - u₁) = 1 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ q₂ * r ^ u₁) h1
    have hr2 : 2 ≤ r ^ (u₁' - u₁) :=
      le_trans hr (Nat.le_self_pow (by omega : u₁' - u₁ ≠ 0) r)
    have hg1 : 1 ≤ g ^ (q₁ - q₂) := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- Build a finite set of places covering all primes dividing any positive integer in a `Finset ℕ`. -/
lemma exists_finset_places_of_nat_finset (S : Finset ℕ) (hpos : ∀ n ∈ S, 1 ≤ n) :
    ∃ T : Finset (FinitePlace ℚ), ∀ n ∈ S, IsTUnit T (n : ℚ) := by
  classical
  have h1 : ∀ n ∈ S, ∃ Tn : Finset (FinitePlace ℚ), IsTUnit Tn (n : ℚ) := fun n hn => by
    have hne : n ≠ 0 := by have := hpos n hn; omega
    obtain ⟨Tn, hTn⟩ := exists_finset_places_of_nat_ne_zero n hne
    exact ⟨Tn, by simpa using hTn (n : ℤ) (by exact_mod_cast hne) ⟨1, by simp⟩⟩
  choose Tn hTn using h1
  refine ⟨S.attach.biUnion (fun x => Tn x.1 x.2), fun n hn => ?_⟩
  exact isTUnit_mono (Finset.subset_biUnion_of_mem (fun x => Tn x.1 x.2) (Finset.mem_attach S ⟨n, hn⟩))
    (hTn n hn)

/-- Helper for `bad_u1_card_le` (Subcase B impossibility via Evertse): given `T`-unit terms `y` on
`Active ⊆ Fin (1 + 2 * s)` (`s < J`) with `k₀ ∈ Active`, `y k₀ > 0`, bounded individual magnitudes,
and exponentially small total sum, there must exist a subset `I ⊆ Active` containing `k₀` with
`∑ k ∈ I, y k = 0`. -/
lemma bad_u1_exists_zero_subset {s J C_coeff L_Ev r L''_r : ℕ} (hs_lt : s < J) (hr2 : 2 ≤ r)
    (hL''_ge_LEv : L_Ev ≤ L''_r)
    {δ ρ ε₁ η C_Ev : ℝ} (hδ0 : 0 < δ) (hρ0 : 0 < ρ) (hε₁_pos : 0 < ε₁)
    (hη_def : η = ρ * ε₁ / 12) (hη_pos : 0 < η) (hCEv_pos : 0 < C_Ev)
    (hC_coeff_pos : 1 ≤ C_coeff)
    (hLEv_ineq : ((8 / δ) + 1) * (2 : ℝ) ^ (-(ε₁ / 2) * (L_Ev : ℝ)) < C_Ev * (C_coeff : ℝ) ^ (-η))
    {T : Finset (FinitePlace ℚ)}
    (hC_ev_bd : ∀ m ∈ Finset.Icc 1 (1 + 2 * J), ∀ x : Fin m → ℤ,
      (∀ i, IsTUnit T (x i : ℚ)) → (∀ W : Finset (Fin m), W.Nonempty → ∑ i ∈ W, x i ≠ 0) →
      C_Ev * (⨆ i, |(x i : ℝ)|) ^ (1 - η) ≤ |∑ i, (x i : ℝ)|)
    {y : Fin (1 + 2 * s) → ℤ} {Active : Finset (Fin (1 + 2 * s))} {k₀ : Fin (1 + 2 * s)}
    (hk₀_act : k₀ ∈ Active) (hy0_pos : (0 : ℤ) < y k₀)
    (hy_unit : ∀ k ∈ Active, IsTUnit T (y k : ℚ))
    (hy_bd : ∀ k ∈ Active, |(y k : ℝ)| ≤ (C_coeff : ℝ) * (r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ)))
    (hhi : |(∑ k ∈ Active, (y k : ℝ))| ≤ ((8 / δ) + 1) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ)) :
    ∃ I : Finset (Fin (1 + 2 * s)), I ⊆ Active ∧ k₀ ∈ I ∧ ∑ k ∈ I, y k = 0 := by
  classical
  by_contra hno_zero
  push Not at hno_zero
  let ZeroSubs := (Active.erase k₀).powerset.filter (fun Z => ∑ k ∈ Z, y k = 0)
  have hZS_ne : ZeroSubs.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.sum_empty⟩⟩
  obtain ⟨Z, hZ_mem, hZ_max⟩ := Finset.exists_max_image ZeroSubs Finset.card hZS_ne
  have hZ_sub : Z ⊆ Active.erase k₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ_mem).1
  have hZ_sum : ∑ k ∈ Z, y k = 0 := (Finset.mem_filter.mp hZ_mem).2
  have hk₀_notZ : k₀ ∉ Z := fun h => (Finset.mem_erase.mp (hZ_sub h)).1 rfl
  let I_rem : Finset (Fin (1 + 2 * s)) := Active \ Z
  have hk₀_rem : k₀ ∈ I_rem := Finset.mem_sdiff.mpr ⟨hk₀_act, hk₀_notZ⟩
  have hIrem_sub : I_rem ⊆ Active := Finset.sdiff_subset
  have hIrem_sum : ∑ k ∈ I_rem, y k = ∑ k ∈ Active, y k := by
    have hZ_subA : Z ⊆ Active := hZ_sub.trans (Finset.erase_subset _ _)
    have h := Finset.sum_sdiff hZ_subA (f := y)
    rw [hZ_sum, add_zero] at h; exact h
  have hIrem_nd : ∀ W ⊆ I_rem, W.Nonempty → ∑ k ∈ W, y k ≠ 0 := by
    intro W hW_sub hW_ne hW_sum
    by_cases hk0W : k₀ ∈ W
    · exact hno_zero W (hW_sub.trans hIrem_sub) hk0W hW_sum
    · have hW_er : W ⊆ Active.erase k₀ := fun k hk =>
        Finset.mem_erase.mpr ⟨fun h => hk0W (h ▸ hk), hIrem_sub (hW_sub hk)⟩
      have hdisj : Disjoint Z W := Disjoint.mono_right hW_sub Finset.disjoint_sdiff
      have hZW_mem : Z ∪ W ∈ ZeroSubs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hZ_sub hW_er), ?_⟩
        rw [Finset.sum_union hdisj, hZ_sum, hW_sum, add_zero]
      have hcard := hZ_max (Z ∪ W) hZW_mem
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      have := hW_ne.card_pos; omega
  have hcard_Icc : I_rem.card ∈ Finset.Icc 1 (1 + 2 * J) := by
    rw [Finset.mem_Icc]
    refine ⟨Finset.card_pos.mpr ⟨k₀, hk₀_rem⟩, ?_⟩
    have h1 : I_rem.card ≤ Fintype.card (Fin (1 + 2 * s)) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h1; omega
  let eI : Fin I_rem.card ≃ {k : Fin (1 + 2 * s) // k ∈ I_rem} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I_rem)).symm
  let x_rem : Fin I_rem.card → ℤ := fun a => y (eI a).1
  have hx_unit : ∀ a, IsTUnit T (x_rem a : ℚ) := fun a => hy_unit _ (hIrem_sub (eI a).2)
  have hx_nd : ∀ W : Finset (Fin I_rem.card), W.Nonempty → ∑ a ∈ W, x_rem a ≠ 0 := by
    intro W hW_ne
    let W' : Finset (Fin (1 + 2 * s)) := W.image (fun a => (eI a).1)
    have hsumW : ∑ a ∈ W, x_rem a = ∑ k ∈ W', y k := by
      symm; exact Finset.sum_image (fun a _ b _ h => eI.injective (Subtype.ext h))
    rw [hsumW]
    exact hIrem_nd W' (fun k hk => by rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩; exact (eI a).2)
      (hW_ne.image _)
  have hEv := hC_ev_bd I_rem.card hcard_Icc x_rem hx_unit hx_nd
  have hH_ge_y0 : (y k₀ : ℝ) ≤ ⨆ a : Fin I_rem.card, |(x_rem a : ℝ)| := by
    have ha := le_ciSup (f := fun a : Fin I_rem.card => |(x_rem a : ℝ)|)
      (Set.finite_range _).bddAbove (eI.symm ⟨k₀, hk₀_rem⟩)
    dsimp [x_rem] at ha; rw [Equiv.apply_symm_apply] at ha
    exact le_trans (le_abs_self _) ha
  have : Nonempty (Fin I_rem.card) := ⟨eI.symm ⟨k₀, hk₀_rem⟩⟩
  have hH_le : (⨆ a : Fin I_rem.card, |(x_rem a : ℝ)|) ≤ (C_coeff : ℝ) * (r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ)) := by
    apply ciSup_le; intro a
    exact hy_bd _ (hIrem_sub (eI a).2)
  have hy0_posR : (0 : ℝ) < (y k₀ : ℝ) := by exact_mod_cast hy0_pos
  have hH_pos : 0 < ⨆ a : Fin I_rem.card, |(x_rem a : ℝ)| := lt_of_lt_of_le hy0_posR hH_ge_y0
  have hsum_eqR : (∑ a : Fin I_rem.card, (x_rem a : ℝ)) = (∑ k ∈ Active, (y k : ℝ)) := by
    have h1 : ∑ a : Fin I_rem.card, x_rem a = ∑ k ∈ I_rem, y k := by
      dsimp [x_rem]
      rw [Equiv.sum_comp eI (fun k : {k // k ∈ I_rem} => y k.1), Finset.sum_coe_sort]
    have hZ : ∑ a : Fin I_rem.card, x_rem a = ∑ k ∈ Active, y k := h1.trans hIrem_sum
    exact_mod_cast hZ
  have hlo : C_Ev * (C_coeff : ℝ) ^ (-η) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) * (y k₀ : ℝ) ≤
      |(∑ k ∈ Active, (y k : ℝ))| := by
    rw [← hsum_eqR]
    set H := ⨆ a : Fin I_rem.card, |(x_rem a : ℝ)|
    have hH_split : H ^ (1 - η) = H * H ^ (-η) := by
      rw [sub_eq_add_neg, Real.rpow_add hH_pos, Real.rpow_one]
    have hH_neg_ge : ((C_coeff : ℝ) * (r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ))) ^ (-η) ≤ H ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos hH_pos hH_le (by linarith)
    have hexp_mul : ((r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ))) ^ (-η) = (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) := by
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (r : ℝ))]
      congr 1; rw [hη_def]; field_simp [hρ0.ne']; ring
    have hrpow_mul : ((C_coeff : ℝ) * (r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ))) ^ (-η) =
        (C_coeff : ℝ) ^ (-η) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), hexp_mul]
    rw [hrpow_mul] at hH_neg_ge
    calc C_Ev * (C_coeff : ℝ) ^ (-η) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) * (y k₀ : ℝ)
        = C_Ev * ((y k₀ : ℝ) * ((C_coeff : ℝ) ^ (-η) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)))) := by ring
      _ ≤ C_Ev * (H * H ^ (-η)) := by
          apply mul_le_mul_of_nonneg_left _ hCEv_pos.le
          exact mul_le_mul hH_ge_y0 hH_neg_ge (by positivity) hH_pos.le
      _ = C_Ev * H ^ (1 - η) := by rw [← hH_split]
      _ ≤ |(∑ a : Fin I_rem.card, (x_rem a : ℝ))| := hEv
  have hcomb := le_trans hlo hhi
  have hcancel1 : C_Ev * (C_coeff : ℝ) ^ (-η) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) ≤
      ((8 / δ) + 1) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) :=
    le_of_mul_le_mul_right hcomb hy0_posR
  have hsplit_r : (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) =
      (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [hsplit_r, ← mul_assoc] at hcancel1
  have hcancel2 : C_Ev * (C_coeff : ℝ) ^ (-η) ≤
      ((8 / δ) + 1) * (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) :=
    le_of_mul_le_mul_right hcancel1 (Real.rpow_pos_of_pos (by positivity) _)
  have hr_le_2 : (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) ≤ (2 : ℝ) ^ (-(ε₁ / 2) * (L_Ev : ℝ)) := by
    have h1 : (r : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) ≤ (2 : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hr2)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    have h2 : (2 : ℝ) ^ (-(ε₁ / 2) * (L''_r : ℝ)) ≤ (2 : ℝ) ^ (-(ε₁ / 2) * (L_Ev : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonpos_left (by exact_mod_cast hL''_ge_LEv) (by linarith))
    exact le_trans h1 h2
  have hfinal : C_Ev * (C_coeff : ℝ) ^ (-η) ≤ ((8 / δ) + 1) * (2 : ℝ) ^ (-(ε₁ / 2) * (L_Ev : ℝ)) :=
    le_trans hcancel2 (mul_le_mul_of_nonneg_left hr_le_2 (by positivity))
  linarith [hLEv_ineq]

/-- Helper for `bad_u1_card_le` (Subcase A witness extraction): from a zero-sum subset `I ⊆ Active`
containing `k₀`, minimize `I.card` to obtain a non-degenerate `T`-unit sum equal to `1` and extract
the witnessing triple `(z₀, c, g)`. -/
lemma bad_u1_minimal_zero_to_rat {s J B C_coeff t r exp_r : ℕ} {S_fin : Finset ℕ}
    (hs_lt : s < J) {T : Finset (FinitePlace ℚ)} {RatSet_U : Finset ℚ}
    (hRat_mem : ∀ m ∈ Finset.Icc 1 (2 * J), ∀ z : Fin m → ℚ,
      (∀ i, IsTUnit T (z i)) → ∑ i, z i = 1 →
      (∀ W : Finset (Fin m), W.Nonempty → W ≠ Finset.univ → ∑ i ∈ W, z i ≠ 0) →
      ∀ hm : 0 < m, z ⟨0, hm⟩ ∈ RatSet_U)
    {y : Fin (1 + 2 * s) → ℤ} {Active : Finset (Fin (1 + 2 * s))} {k₀ : Fin (1 + 2 * s)}
    (hk₀_act : k₀ ∈ Active) (hy0_eq : y k₀ = (t : ℤ) * (r ^ exp_r : ℤ)) (hy0_pos : (0 : ℤ) < y k₀)
    (hterm_shape : ∀ k ∈ Active, k ≠ k₀ →
      ∃ c ∈ Finset.Icc (-(C_coeff : ℤ)) (C_coeff : ℤ), c ≠ 0 ∧
      ∃ g ∈ insert B S_fin, ∃ q : ℕ, y k = c * (g ^ q : ℤ))
    (hy_unit : ∀ k ∈ Active, IsTUnit T (y k : ℚ))
    (hex_zero : ∃ I : Finset (Fin (1 + 2 * s)), I ⊆ Active ∧ k₀ ∈ I ∧ ∑ k ∈ I, y k = 0) :
    ∃ z₀ ∈ RatSet_U, ∃ c ∈ Finset.Icc (-(C_coeff : ℤ)) (C_coeff : ℤ),
      c ≠ 0 ∧ ∃ g ∈ insert B S_fin, ∃ q : ℕ,
        z₀ = (c : ℚ) * (g : ℚ) ^ q / (-(t : ℚ) * (r : ℚ) ^ exp_r) := by
  classical
  let GoodSubs := Active.powerset.filter (fun I => k₀ ∈ I ∧ ∑ k ∈ I, y k = 0)
  have hGS_ne : GoodSubs.Nonempty := by
    obtain ⟨I, hIsub, hk0I, hIsum⟩ := hex_zero
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIsub, hk0I, hIsum⟩⟩
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image GoodSubs Finset.card hGS_ne
  have hI_sub : I ⊆ Active := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
  have hk₀_I : k₀ ∈ I := (Finset.mem_filter.mp hI_mem).2.1
  have hI_sum : ∑ k ∈ I, y k = 0 := (Finset.mem_filter.mp hI_mem).2.2
  let I' := I.erase k₀
  have hI'_ne : I'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hIsing : I = {k₀} := by
      ext k; simp only [Finset.mem_singleton]
      constructor
      · intro hk; by_contra hne
        have : k ∈ I' := Finset.mem_erase.mpr ⟨hne, hk⟩
        rw [hempty] at this; exact Finset.notMem_empty k this
      · rintro rfl; exact hk₀_I
    rw [hIsing, Finset.sum_singleton] at hI_sum
    exact hy0_pos.ne' hI_sum
  have hI'_card_Icc : I'.card ∈ Finset.Icc 1 (2 * J) := by
    rw [Finset.mem_Icc]
    refine ⟨hI'_ne.card_pos, ?_⟩
    have h1 : I'.card + 1 = I.card := by
      rw [Finset.card_erase_of_mem hk₀_I]; have := Finset.card_pos.mpr ⟨k₀, hk₀_I⟩; omega
    have h2 : I.card ≤ Fintype.card (Fin (1 + 2 * s)) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h2; omega
  let eI' : Fin I'.card ≃ {k : Fin (1 + 2 * s) // k ∈ I'} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe I')).symm
  let z : Fin I'.card → ℚ := fun a => (y (eI' a).1 : ℚ) / (-(y k₀ : ℚ))
  have hy0Q_ne : (-(y k₀ : ℚ)) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hy0_pos.ne')
  have hz_unit : ∀ a, IsTUnit T (z a) := fun a =>
    isTUnit_div (hy_unit _ (hI_sub (Finset.mem_of_mem_erase (eI' a).2))) (isTUnit_neg (hy_unit k₀ hk₀_act))
  have hz_sum : ∑ a : Fin I'.card, z a = 1 := by
    dsimp [z]; rw [← Finset.sum_div]
    have h1 : ∑ a : Fin I'.card, (y (eI' a).1 : ℚ) = ∑ k ∈ I', (y k : ℚ) := by
      rw [Equiv.sum_comp eI' (fun k : {k // k ∈ I'} => (y k.1 : ℚ)),
        Finset.sum_coe_sort I' (fun k => (y k : ℚ))]
    rw [h1]
    have h2 : (y k₀ : ℚ) + ∑ k ∈ I', (y k : ℚ) = 0 := by
      rw [Finset.add_sum_erase I (fun k => (y k : ℚ)) hk₀_I]; exact_mod_cast hI_sum
    have h3 : ∑ k ∈ I', (y k : ℚ) = -(y k₀ : ℚ) := by linarith
    rw [h3, div_self hy0Q_ne]
  have hz_nd : ∀ W : Finset (Fin I'.card), W.Nonempty → W ≠ Finset.univ → ∑ a ∈ W, z a ≠ 0 := by
    intro W hW_ne hW_neq hW_sum
    dsimp [z] at hW_sum; rw [← Finset.sum_div, div_eq_zero_iff] at hW_sum
    have hW_zero : ∑ a ∈ W, (y (eI' a).1 : ℚ) = 0 := hW_sum.resolve_right hy0Q_ne
    let W' : Finset (Fin (1 + 2 * s)) := W.image (fun a => (eI' a).1)
    have hW'_sub : W' ⊆ I' := fun k hk => by rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩; exact (eI' a).2
    have hW'_sum : ∑ k ∈ W', y k = 0 := by
      have h1 : ∑ k ∈ W', (y k : ℚ) = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => eI'.injective (Subtype.ext h))]; exact hW_zero
      exact_mod_cast h1
    have hIW_mem : I \ W' ∈ GoodSubs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hI_sub),
        Finset.mem_sdiff.mpr ⟨hk₀_I, fun h => (Finset.mem_erase.mp (hW'_sub h)).1 rfl⟩, ?_⟩
      have hsubI : W' ⊆ I := hW'_sub.trans (Finset.erase_subset _ _)
      have := Finset.sum_sdiff hsubI (f := y)
      linarith
    have hcard_le := hI_min (I \ W') hIW_mem
    have hW'_ne : W'.Nonempty := hW_ne.image _
    have hcard_lt : (I \ W').card < I.card := by
      have hsubI : W' ⊆ I := hW'_sub.trans (Finset.erase_subset _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubI]
      have := hW'_ne.card_pos; have := Finset.card_le_card hsubI; omega
    omega
  have hm_pos : 0 < I'.card := hI'_ne.card_pos
  let kStar : Fin (1 + 2 * s) := (eI' ⟨0, hm_pos⟩).1
  have hkStar_mem : kStar ∈ I' := (eI' ⟨0, hm_pos⟩).2
  have hkStar_ne : kStar ≠ k₀ := (Finset.mem_erase.mp hkStar_mem).1
  have hkStar_act : kStar ∈ Active := hI_sub (Finset.mem_of_mem_erase hkStar_mem)
  obtain ⟨c, hcI, hcne, g, hg, q, hykStar⟩ := hterm_shape kStar hkStar_act hkStar_ne
  have hz0_mem : z ⟨0, hm_pos⟩ ∈ RatSet_U := hRat_mem I'.card hI'_card_Icc z hz_unit hz_sum hz_nd hm_pos
  refine ⟨z ⟨0, hm_pos⟩, hz0_mem, c, hcI, hcne, g, hg, q, ?_⟩
  dsimp [z, kStar]
  rw [hykStar, hy0_eq]
  push_cast; ring

/-- Core S-unit + Evertse bound for Group 3: for fixed `B, S_fin, R_fin, T_max, δ, ρ`, there exist
`C_bad` and `K_min_ev` (independent of `K₀, ΔK, a₀, b`) such that for every `K₀ ≥ K_min_ev`,
`(ρ/2) K₀ ≤ ΔK ≤ ρ K₀`, `a₀`, `b` in `S_fin`, `r ∈ R_fin`, and `t ∈ Icc 1 T_max`, the number of
`u₁ < L''_r` with `(δ / 16) * L''_r ≤ u₁` admitting some `u₂ ≤ u₁ - (δ / 16) * L''_r` with
`δ / 4 ≤ ‖Zchar ... (t * (r^{A_r+u₁} - r^{A_r+u₂}))‖` is at most `C_bad`. -/
lemma bad_u1_card_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {S_fin R_fin : Finset ℕ}
    (hS_ge2 : ∀ s ∈ S_fin, 2 ≤ s) (hR_ge2 : ∀ r ∈ R_fin, 2 ≤ r)
    (hIndep : ∀ r ∈ R_fin, ∀ g ∈ insert B S_fin, ¬ MultDependent r g)
    {T_max D_top : ℕ} (hT_max : 1 ≤ T_max) (hD_top : 2 * T_max ≤ 2 ^ D_top)
    {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C_bad K_min_ev : ℕ, 2 ≤ K_min_ev ∧
      ∀ (K₀ ΔK : ℕ) (a₀ : ℤ) (b : ℕ → ℕ),
        K_min_ev ≤ K₀ →
        (ρ / 2) * (K₀ : ℝ) ≤ (ΔK : ℝ) → (ΔK : ℝ) ≤ ρ * (K₀ : ℝ) →
        (∀ k, b k ∈ S_fin) →
        ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max,
          let A_r := ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
          let B_r := ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
          let L''_r := (B_r - A_r) - D_top
          ((Finset.range L''_r).filter fun u₁ : ℕ =>
            (δ / 16) * (L''_r : ℝ) ≤ (u₁ : ℝ) ∧
            ∃ u₂ : ℕ, u₂ < u₁ ∧ (u₂ : ℝ) ≤ (u₁ : ℝ) - (δ / 16) * (L''_r : ℝ) ∧
              δ / 4 ≤ ‖Zchar B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) ΔK
                ((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)))‖).card ≤ C_bad := by
  classical
  have hB2 : 2 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1.le
  let s_max : ℕ := S_fin.sup id + 2
  have hs_max_ge : ∀ s ∈ S_fin, 2 ≤ s ∧ s ≤ s_max := fun s hs =>
    ⟨hS_ge2 s hs, le_trans (Finset.le_sup (f := id) hs) (Nat.le_add_right _ 2)⟩
  -- 1. Choose fixed Neumann truncation parameters `J, T₀, L_freq` depending only on `B, s_max, δ`
  have hJ_ex : ∃ J : ℕ, 1 ≤ J ∧ (1 / 4 : ℝ) ^ J ≤ δ / 16 := by
    have ht : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 16))).exists_forall_of_atTop
    exact ⟨max N 1, le_max_right _ _, (hN (max N 1) (le_max_left _ _)).le⟩
  obtain ⟨J, hJ1, hJ_bd⟩ := hJ_ex
  have hT₀_ex : ∃ T₀ : ℕ, 2 ≤ T₀ ∧
      2 * (20000 * (1 / (B : ℝ)) ^ (T₀ - 1) * (4 + Real.log (B : ℝ)) / (B : ℝ)) ≤ δ / 32 := by
    have hlt1 : (1 / (B : ℝ)) < 1 := by rw [div_lt_one hB_pos]; exact hB1
    have ht : Tendsto (fun n : ℕ => (1 / (B : ℝ)) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
    let C0 : ℝ := 40000 * (4 + Real.log (B : ℝ)) / (B : ℝ)
    have hC0_pos : 0 < C0 := by positivity
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (δ / 32) / C0))).exists_forall_of_atTop
    refine ⟨max (N + 1) 2, le_max_right _ _, ?_⟩
    have h1 := (hN (max (N + 1) 2 - 1) (by omega)).le
    have h2 : C0 * (1 / (B : ℝ)) ^ (max (N + 1) 2 - 1) ≤ δ / 32 := by
      have := (le_div_iff₀' hC0_pos).mp h1; linarith
    dsimp [C0] at h2
    linarith [show 2 * (20000 * (1 / (B : ℝ)) ^ (max (N + 1) 2 - 1) * (4 + Real.log (B : ℝ)) / (B : ℝ)) =
      40000 * (4 + Real.log (B : ℝ)) / (B : ℝ) * (1 / (B : ℝ)) ^ (max (N + 1) 2 - 1) by ring]
  obtain ⟨T₀, hT₀, hT₀_bd⟩ := hT₀_ex
  have hL_ex : ∃ L_freq : ℕ, 1 ≤ L_freq ∧
      2 * ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 ≤ δ / 32 := by
    obtain ⟨L, hL⟩ := exists_nat_gt ((s_max : ℝ) * (B : ℝ) * (8 / Real.sqrt δ))
    refine ⟨max L 1, le_max_right _ _, ?_⟩
    have hL_pos : (0 : ℝ) < (max L 1 : ℕ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hgt : (s_max : ℝ) * (B : ℝ) * (8 / Real.sqrt δ) < ((max L 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hL (by exact_mod_cast le_max_left L 1)
    have hdiv : (s_max : ℝ) * (B : ℝ) / ((max L 1 : ℕ) : ℝ) < Real.sqrt δ / 8 := by
      rw [div_lt_iff₀ hL_pos]
      have h1 : (s_max : ℝ) * (B : ℝ) * (8 / Real.sqrt δ) * (Real.sqrt δ / 8) = (s_max : ℝ) * (B : ℝ) := by
        field_simp [hsqrt_pos.ne']
      nlinarith
    have hsq : ((s_max : ℝ) * (B : ℝ) / ((max L 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.sqrt δ / 8) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv.le 2
    have hsq_eq : (Real.sqrt δ / 8) ^ 2 = δ / 64 := by
      rw [div_pow, Real.sq_sqrt hδ0.le]; norm_num
    linarith
  obtain ⟨L_freq, hL_freq, hL_bd⟩ := hL_ex
  have heps_bd : 2 * epsBad B s_max T₀ L_freq ≤ δ / 16 := by
    unfold epsBad; linarith
  -- 2. Fixed coefficient bound `C_coeff` and fixed finite set of places `T`
  let M_max : ℕ := B ^ (T₀ + 1) + L_freq + 1
  let C_coeff : ℕ := max T_max (max L_freq M_max)
  have hC_coeff_pos : 1 ≤ C_coeff := le_trans hT_max (le_max_left _ _)
  let NatPool : Finset ℕ := insert B (S_fin ∪ R_fin ∪ Finset.Icc 1 C_coeff)
  have hNatPool_pos : ∀ n ∈ NatPool, 1 ≤ n := by
    intro n hn
    simp only [NatPool, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc] at hn
    rcases hn with rfl | ((h | h) | h)
    · omega
    · have := hS_ge2 n h; omega
    · have := hR_ge2 n h; omega
    · exact h.1
  obtain ⟨T, hT_unit⟩ := exists_finset_places_of_nat_finset NatPool hNatPool_pos
  -- 3. Fixed finite set `RatSet_U : Finset ℚ` from `sunit_eq_finite` for all `1 ≤ m ≤ 2 * J`
  have hFinU : ∀ m ∈ Finset.Icc 1 (2 * J),
      Set.Finite {q : ℚ | ∃ z : Fin m → ℚ,
        (∀ i, IsTUnit T (z i)) ∧ (∑ i, z i = 1) ∧
        (∀ s : Finset (Fin m), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, z i ≠ 0) ∧
        ∃ hm : 0 < m, q = z ⟨0, hm⟩} := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hfin := sunit_eq_finite T m hm1
    refine (hfin.image (fun z => z ⟨0, by omega⟩)).subset ?_
    rintro q ⟨z, hU, hS, hND, _, rfl⟩
    exact ⟨z, ⟨hU, hS, hND⟩, rfl⟩
  let RatSet_U : Finset ℚ := (Finset.Icc 1 (2 * J)).attach.biUnion
    (fun m => (hFinU m.1 m.2).toFinset)
  -- 4. Fixed Evertse lower bound constant `C_Ev > 0` for all `1 ≤ m ≤ 1 + 2 * J` with `η = ρ * (δ / 16) / 12`
  let ε₁ : ℝ := δ / 16
  have hε₁_pos : 0 < ε₁ := by positivity
  let η : ℝ := ρ * ε₁ / 12
  have hη_pos : 0 < η := by positivity
  have hEv_all : ∀ m ∈ Finset.Icc 1 (1 + 2 * J),
      ∃ C : ℝ, 0 < C ∧ ∀ x : Fin m → ℤ,
        (∀ i, IsTUnit T (x i : ℚ)) →
        (∀ s : Finset (Fin m), s.Nonempty → ∑ i ∈ s, x i ≠ 0) →
        C * ((⨆ i : Fin m, |(x i : ℝ)|) ^ (1 - η)) ≤ |(∑ i : Fin m, (x i : ℝ))| := by
    intro m hm
    exact evertse_sunit_lower_bound T m (Finset.mem_Icc.mp hm).1 η hη_pos
  choose C_ev_fn hC_ev_pos hC_ev_bd using hEv_all
  have hIcc_ne : (Finset.Icc 1 (1 + 2 * J)).attach.Nonempty :=
    ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, Finset.mem_attach _ _⟩
  let C_Ev : ℝ := (Finset.Icc 1 (1 + 2 * J)).attach.inf' hIcc_ne (fun m => C_ev_fn m.1 m.2)
  have hCEv_pos : 0 < C_Ev := by
    rw [Finset.lt_inf'_iff]; intro m _; exact hC_ev_pos m.1 m.2
  -- 5. Choose `L_Ev` large enough so Evertse rules out Subcase B and `ε₁ * L''_r ≥ 1`
  have hLEv_ex : ∃ L_Ev : ℕ, 1 ≤ L_Ev ∧ 1 ≤ ε₁ * (L_Ev : ℝ) ∧
      ((8 / δ) + 1) * (2 : ℝ) ^ (-(ε₁ / 2) * (L_Ev : ℝ)) < C_Ev * (C_coeff : ℝ) ^ (-η) := by
    have hrhs_pos : 0 < C_Ev * (C_coeff : ℝ) ^ (-η) :=
      mul_pos hCEv_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hlt1 : ((2 : ℝ) ^ (-(ε₁ / 2))) < 1 := by
      have hneg : -(ε₁ / 2) < 0 := by linarith
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (-(ε₁ / 2))) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _) hlt1
    have hcoeff_pos : (0 : ℝ) < (8 / δ) + 1 := by positivity
    obtain ⟨N₁, hN₁⟩ := (ht.eventually (gt_mem_nhds (div_pos hrhs_pos hcoeff_pos))).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / ε₁)
    let L := max (max N₁ N₂) 1
    refine ⟨L, le_max_right _ _, ?_, ?_⟩
    · have h1 : 1 / ε₁ < (L : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_max_right N₁ N₂) (le_max_left _ _))
      have := (div_lt_iff₀ hε₁_pos).mp h1; linarith
    · have h1 := hN₁ L (le_trans (le_max_left N₁ N₂) (le_max_left _ _))
      have hpow_eq : ((2 : ℝ) ^ (-(ε₁ / 2))) ^ L = (2 : ℝ) ^ (-(ε₁ / 2) * (L : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      rw [hpow_eq] at h1
      have := (lt_div_iff₀' hcoeff_pos).mp h1
      linarith
  obtain ⟨L_Ev, hLEv1, hLEv_eps, hLEv_ineq⟩ := hLEv_ex
  -- 6. Choose `K_min_ev ≥ 2` so that for all `r ∈ R_fin`, `K₀ ≥ K_min_ev`, `(ρ/2) K₀ ≤ ΔK`:
  --    `(ΔK : ℝ) * logb r B ≥ 2 * (D_top + L_Ev + 2)` (hence `L''_r ≥ L_Ev` and `ΔK * logb r B ≤ 2 * L''_r`).
  have hlog_min : ∃ c_log : ℝ, 0 < c_log ∧ ∀ r ∈ R_fin, c_log ≤ Real.logb (r : ℝ) (B : ℝ) := by
    by_cases hRne : R_fin.Nonempty
    · refine ⟨R_fin.inf' hRne (fun r => Real.logb (r : ℝ) (B : ℝ)), ?_, fun r hr => Finset.inf'_le _ hr⟩
      rw [Finset.lt_inf'_iff]; intro r hr
      exact Real.logb_pos (by exact_mod_cast (by have := hR_ge2 r hr; omega : 1 < r)) hB1
    · rw [Finset.not_nonempty_iff_eq_empty] at hRne
      exact ⟨1, zero_lt_one, by simp [hRne]⟩
  obtain ⟨c_log, hc_log_pos, hc_log_le⟩ := hlog_min
  obtain ⟨K_min_raw, hK_min_raw⟩ := exists_nat_gt ((4 * ((D_top + L_Ev + 2 : ℕ) : ℝ)) / (ρ * c_log))
  let K_min_ev : ℕ := max K_min_raw 2
  let C_bad : ℕ := RatSet_U.card * (2 * C_coeff + 1) * (insert B S_fin).card
  refine ⟨C_bad, K_min_ev, le_max_right _ _, ?_⟩
  intro K₀ ΔK a₀ b hK₀ hΔK_lo hΔK_hi hb r hr t ht
  dsimp only
  set A_r := ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
  set B_r := ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
  set L'_r := B_r - A_r
  set L''_r := L'_r - D_top
  have hr2 : 2 ≤ r := hR_ge2 r hr
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have ht1 : 1 ≤ t ∧ t ≤ T_max := Finset.mem_Icc.mp ht
  have hlog_ge : c_log ≤ Real.logb (r : ℝ) (B : ℝ) := hc_log_le r hr
  have hlog_pos : 0 < Real.logb (r : ℝ) (B : ℝ) := lt_of_lt_of_le hc_log_pos hlog_ge
  have hΔlog_ge : 2 * ((D_top + L_Ev + 2 : ℕ) : ℝ) ≤ (ΔK : ℝ) * Real.logb (r : ℝ) (B : ℝ) := by
    have hKgt : (4 * ((D_top + L_Ev + 2 : ℕ) : ℝ)) / (ρ * c_log) < (K₀ : ℝ) :=
      lt_of_lt_of_le hK_min_raw (by exact_mod_cast le_trans (le_max_left K_min_raw 2) hK₀)
    have h1 : 4 * ((D_top + L_Ev + 2 : ℕ) : ℝ) < (K₀ : ℝ) * (ρ * c_log) :=
      (div_lt_iff₀ (mul_pos hρ0 hc_log_pos)).mp hKgt
    have h2 : (ρ / 2) * (K₀ : ℝ) * c_log ≤ (ΔK : ℝ) * Real.logb (r : ℝ) (B : ℝ) :=
      mul_le_mul hΔK_lo hlog_ge hc_log_pos.le (by positivity)
    linarith
  have hAB : A_r ≤ B_r := Nat.ceil_mono (by
    have hK : (K₀ : ℝ) ≤ ((K₀ + ΔK : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K₀ ΔK
    exact mul_le_mul_of_nonneg_right hK hlog_pos.le)
  have hL'_ge : (ΔK : ℝ) * Real.logb (r : ℝ) (B : ℝ) - 1 < (L'_r : ℝ) := by
    have hB_ge : ((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ) ≤ (B_r : ℝ) := Nat.le_ceil _
    have hA_lt : (A_r : ℝ) < (K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsub : (L'_r : ℝ) = (B_r : ℝ) - (A_r : ℝ) := Nat.cast_sub hAB
    push_cast at hB_ge; linarith
  have hL''_ge_half : (1 / 2 : ℝ) * ((ΔK : ℝ) * Real.logb (r : ℝ) (B : ℝ)) ≤ (L''_r : ℝ) := by
    have hL'_gtD : D_top ≤ L'_r := by
      have : (D_top : ℝ) < (L'_r : ℝ) := by push_cast at hΔlog_ge; linarith
      exact_mod_cast this.le
    have hsub : (L''_r : ℝ) = (L'_r : ℝ) - (D_top : ℝ) := Nat.cast_sub hL'_gtD
    push_cast at hΔlog_ge; linarith
  have hL''_ge_LEv : L_Ev ≤ L''_r := by
    have : (L_Ev : ℝ) ≤ (L''_r : ℝ) := by push_cast at hΔlog_ge; linarith
    exact_mod_cast this
  have hBK_le_rpow : (B : ℝ) ^ (K₀ + ΔK) ≤ (r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ)) := by
    have hK_le : ((K₀ + ΔK : ℕ) : ℝ) ≤ (3 / ρ) * (ΔK : ℝ) := by
      have h1 : (K₀ : ℝ) ≤ (2 / ρ) * (ΔK : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]; linarith
      push_cast
      have h2 : (ΔK : ℝ) ≤ (1 / ρ) * (ΔK : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hρ0]; nlinarith
      linarith [show (2 / ρ) * (ΔK : ℝ) + (1 / ρ) * (ΔK : ℝ) = (3 / ρ) * (ΔK : ℝ) by ring]
    have hexp : ((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ) ≤ (6 / ρ) * (L''_r : ℝ) := by
      calc ((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)
          ≤ ((3 / ρ) * (ΔK : ℝ)) * Real.logb (r : ℝ) (B : ℝ) :=
            mul_le_mul_of_nonneg_right hK_le hlog_pos.le
        _ = (6 / ρ) * ((1 / 2) * ((ΔK : ℝ) * Real.logb (r : ℝ) (B : ℝ))) := by ring
        _ ≤ (6 / ρ) * (L''_r : ℝ) := mul_le_mul_of_nonneg_left hL''_ge_half (by positivity)
    calc (B : ℝ) ^ (K₀ + ΔK) = (B : ℝ) ^ ((K₀ + ΔK : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (r : ℝ) ^ (((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) := (rpow_logb_nat hB2 hr2 _).symm
      _ ≤ (r : ℝ) ^ ((6 / ρ) * (L''_r : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr1.le hexp
  -- Define `BadU` and show every `u₁ ∈ BadU` falls into Subcase A, giving a triple `(z₀, c, g)`!
  set BadU := (Finset.range L''_r).filter fun u₁ : ℕ =>
    ε₁ * (L''_r : ℝ) ≤ (u₁ : ℝ) ∧
    ∃ u₂ : ℕ, u₂ < u₁ ∧ (u₂ : ℝ) ≤ (u₁ : ℝ) - ε₁ * (L''_r : ℝ) ∧
      δ / 4 ≤ ‖Zchar B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) ΔK
        ((t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ)))‖
  have hSubA : ∀ u₁ ∈ BadU, ∃ z₀ ∈ RatSet_U, ∃ c ∈ Finset.Icc (-(C_coeff : ℤ)) (C_coeff : ℤ),
      c ≠ 0 ∧ ∃ g ∈ insert B S_fin, ∃ q : ℕ,
        z₀ = (c : ℚ) * (g : ℚ) ^ q / (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁)) := by
    intro u₁ hu₁
    obtain ⟨hu₁_lt, hu₁_ge, u₂, hu₂_lt, hu₂_gap, hZlarge⟩ := Finset.mem_filter.mp hu₁
    have hu₁_lt' : u₁ < L''_r := Finset.mem_range.mp hu₁_lt
    set K := K₀ + ΔK
    set ζ₀ : ℤ := (t : ℤ) * ((r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ))
    have hζ₀_pos : 0 < ζ₀ := by
      have hpow_lt : r ^ (A_r + u₂) < r ^ (A_r + u₁) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hltZ : ((r ^ (A_r + u₂) : ℕ) : ℤ) < ((r ^ (A_r + u₁) : ℕ) : ℤ) := by exact_mod_cast hpow_lt
      have hsub_pos : (0 : ℤ) < (r ^ (A_r + u₁) : ℤ) - (r ^ (A_r + u₂) : ℤ) := by push_cast at hltZ; omega
      exact mul_pos (by exact_mod_cast (by omega : 0 < t)) hsub_pos
    have hdom : InDom B K₀ K K ζ₀ := by
      refine ⟨Nat.le_add_right K₀ ΔK, le_rfl, ?_⟩
      have hlt_Br : (A_r + u₁) + D_top < B_r := by
        dsimp only [L''_r, L'_r] at hu₁_lt'
        omega
      have hrn := nat_pow_lt_div_of_lt_ceil_sub hB2 hr2 K D_top (A_r + u₁) hlt_Br
      have h2ζ : 2 * |(ζ₀ : ℝ)| ≤ (B : ℝ) ^ K := by
        rw [abs_of_pos (by exact_mod_cast hζ₀_pos)]
        have hle1 : (ζ₀ : ℝ) ≤ (t : ℝ) * (r : ℝ) ^ (A_r + u₁) := by
          dsimp [ζ₀]; push_cast
          have hnn : (0 : ℝ) ≤ (t : ℝ) * (r : ℝ) ^ (A_r + u₂) := by positivity
          linarith
        have h2t : 2 * (t : ℝ) ≤ (2 : ℝ) ^ D_top := by
          exact_mod_cast le_trans (Nat.mul_le_mul_left 2 ht1.2) hD_top
        calc 2 * (ζ₀ : ℝ) ≤ (2 * (t : ℝ)) * (r : ℝ) ^ (A_r + u₁) := by linarith
          _ ≤ (2 : ℝ) ^ D_top * ((B : ℝ) ^ K / (2 : ℝ) ^ D_top) :=
              mul_le_mul h2t hrn.le (by positivity) (by positivity)
          _ = (B : ℝ) ^ K := by field_simp [show (2 : ℝ) ^ D_top ≠ 0 by positivity]
      exact_mod_cast h2ζ
    have hZlarge' : δ / 4 ≤ ‖Zchar B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) (K - K₀) ζ₀‖ := by
      simpa [K, Nat.add_sub_cancel_left] using hZlarge
    obtain ⟨s, hs_lt, P, hζs_lt⟩ := exists_good_path_of_large_Zchar hB
      (fun k => hs_max_ge (b k) (hb k)) K₀ K T₀ L_freq J hT₀ hL_freq a₀ hdom hδ0 hJ_bd heps_bd hZlarge'
    obtain ⟨M, hM_bd, hj_le, hunroll⟩ := P.unroll hB2 (fun k => hS_ge2 (b k) (hb k))
    -- Pack the `1 + 2 * s` terms into `y : Fin (1 + 2 * s) → ℤ`
    let y : Fin (1 + 2 * s) → ℤ := fun k =>
      if hk : k.1 = 0 then (t : ℤ) * (r ^ (A_r + u₁) : ℤ)
      else if k.1 % 2 = 1 then
        P.ℓ ⟨(k.1 - 1) / 2, by have := k.2; omega⟩ *
          (Qscale B (b (P.j ⟨(k.1 - 1) / 2, by have := k.2; omega⟩))
            (P.j ⟨(k.1 - 1) / 2, by have := k.2; omega⟩) : ℤ)
      else
        M ⟨(k.1 - 2) / 2, by have := k.2; omega⟩ *
          (B ^ (P.j ⟨(k.1 - 2) / 2, by have := k.2; omega⟩ - 1) : ℤ)
    let k₀ : Fin (1 + 2 * s) := ⟨0, by omega⟩
    have hy0_eq : y k₀ = (t : ℤ) * (r ^ (A_r + u₁) : ℤ) := by simp [y, k₀]
    have hy0_pos : (0 : ℤ) < y k₀ := by
      rw [hy0_eq]; exact mul_pos (by exact_mod_cast (by omega : 0 < t)) (by positivity)
    have hsum_y : ∑ k : Fin (1 + 2 * s), y k =
        P.ζ (Fin.last s) + (t : ℤ) * (r ^ (A_r + u₂) : ℤ) := by
      have hsplit : ∑ k : Fin (1 + 2 * s), y k =
          y k₀ + ∑ i : Fin s, (y ⟨1 + 2 * i.1, by omega⟩ + y ⟨2 + 2 * i.1, by omega⟩) := by
        rw [← Equiv.sum_comp (finCongr (Nat.add_comm (2 * s) 1)) y, Fin.sum_univ_succ]
        congr 1
        have hpair : ∀ n : ℕ, (f : Fin (2 * n) → ℤ) →
            ∑ a : Fin (2 * n), f a = ∑ i : Fin n, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩) := by
          intro n; induction n with
          | zero => intro f; simp
          | succ n ih =>
            intro f
            have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            have hsum_end : ∑ a : Fin (2 * (n + 1)), f a =
                (∑ a : Fin (2 * n), f ⟨a.1, by omega⟩) +
                  (f ⟨2 * n, by omega⟩ + f ⟨2 * n + 1, by omega⟩) := by
              let e : Fin (2 * (n + 1)) ≃ Fin ((2 * n + 1) + 1) := finCongr h2n
              rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              simp only [e, finCongr_symm, finCongr_apply, Fin.val_castSucc, Fin.val_last, add_assoc]
              rfl
            rw [hsum_end, ih (fun a => f ⟨a.1, by omega⟩), Fin.sum_univ_castSucc]
            simp
        have h2s := hpair s (fun a => y ⟨a.1 + 1, by omega⟩)
        have hrew1 : ∑ a : Fin (2 * s), y ((finCongr (Nat.add_comm (2 * s) 1)) a.succ) =
            ∑ a : Fin (2 * s), y ⟨a.1 + 1, by omega⟩ :=
          Finset.sum_congr rfl fun a _ => by congr 1
        rw [hrew1, h2s]
        refine Finset.sum_congr rfl fun i _ => by congr 2 <;> ext <;> dsimp <;> omega
      rw [hsplit]
      have hterm_i : ∀ i : Fin s, y ⟨1 + 2 * i.1, by omega⟩ + y ⟨2 + 2 * i.1, by omega⟩ =
          P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) + M i * (B ^ (P.j i - 1) : ℤ) := by
        intro i
        have h1 : y ⟨1 + 2 * i.1, by omega⟩ = P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) := by
          dsimp [y]; rw [dif_neg (by omega), if_pos (by omega)]
          have hi : (⟨(1 + 2 * i.1 - 1) / 2, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
          rw [hi]
        have h2 : y ⟨2 + 2 * i.1, by omega⟩ = M i * (B ^ (P.j i - 1) : ℤ) := by
          dsimp [y]; rw [dif_neg (by omega), if_neg (by omega)]
          have hi : (⟨(2 + 2 * i.1 - 2) / 2, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
          rw [hi]
        rw [h1, h2]
      simp_rw [hterm_i]
      rw [hy0_eq]
      have : ζ₀ + (t : ℤ) * (r ^ (A_r + u₂) : ℤ) = (t : ℤ) * (r ^ (A_r + u₁) : ℤ) := by dsimp [ζ₀]; ring
      linarith [hunroll]
    -- Every nonzero `y k` is a `T`-unit of the form `c * g^q` (for `k ≠ k₀`) and `|y k| ≤ C_coeff * B^K`
    let Active : Finset (Fin (1 + 2 * s)) := Finset.univ.filter (fun k => y k ≠ 0)
    have hk₀_act : k₀ ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0_pos.ne'⟩
    have hsum_act : ∑ k ∈ Active, y k = ∑ k : Fin (1 + 2 * s), y k :=
      Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
        by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hterm_shape : ∀ k ∈ Active, k ≠ k₀ →
        ∃ c ∈ Finset.Icc (-(C_coeff : ℤ)) (C_coeff : ℤ), c ≠ 0 ∧
        ∃ g ∈ insert B S_fin, ∃ q : ℕ, y k = c * (g ^ q : ℤ) := by
      intro k hk hne
      have hyne : y k ≠ 0 := (Finset.mem_filter.mp hk).2
      have hk0 : k.1 ≠ 0 := fun h => hne (Fin.ext h)
      dsimp [y] at hyne ⊢
      rw [dif_neg hk0] at hyne ⊢
      by_cases hodd : k.1 % 2 = 1
      · rw [if_pos hodd] at hyne ⊢
        let i : Fin s := ⟨(k.1 - 1) / 2, by have := k.2; omega⟩
        have hℓ_ne : P.ℓ i ≠ 0 := left_ne_zero_of_mul hyne
        have hℓ_bd : (P.ℓ i).natAbs ≤ C_coeff :=
          le_trans (P.good_step i).2 (le_trans (le_max_left _ _) (le_max_right _ _))
        refine ⟨P.ℓ i, Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hℓ_bd)),
          hℓ_ne, b (P.j i), Finset.mem_insert_of_mem (hb _),
          Nat.log (b (P.j i)) (B ^ (P.j i - 1)), ?_⟩
        simp only [Qscale, i]; push_cast; rfl
      · rw [if_neg hodd] at hyne ⊢
        let i : Fin s := ⟨(k.1 - 2) / 2, by have := k.2; omega⟩
        have hM_ne : M i ≠ 0 := left_ne_zero_of_mul hyne
        have hM_c : (M i).natAbs ≤ C_coeff :=
          le_trans (hM_bd i) (le_trans (le_max_right _ _) (le_max_right _ _))
        refine ⟨M i, Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hM_c)),
          hM_ne, B, Finset.mem_insert_self B S_fin, P.j i - 1, rfl⟩
    have hy_unit : ∀ k ∈ Active, IsTUnit T (y k : ℚ) := by
      intro k hk
      by_cases hkk0 : k = k₀
      · subst hkk0; rw [hy0_eq, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast]
        have htU : IsTUnit T (t : ℚ) := hT_unit t (by
          simp only [NatPool, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
          exact Or.inr (Or.inr ⟨ht1.1, le_trans ht1.2 (le_max_left _ _)⟩))
        have hrU : IsTUnit T (r : ℚ) := hT_unit r (by
          simp only [NatPool, Finset.mem_insert, Finset.mem_union]; exact Or.inr (Or.inl (Or.inr hr)))
        have hrpow : ∀ n : ℕ, IsTUnit T ((r : ℚ) ^ n) := fun n => by
          induction n with
          | zero => simpa using isTUnit_one T
          | succ n ih => rw [pow_succ]; exact isTUnit_mul ih hrU
        exact isTUnit_mul htU (hrpow _)
      · obtain ⟨c, hcI, hcne, g, hg, q, hyk⟩ := hterm_shape k hk hkk0
        rw [hyk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        have hc_abs_le : c.natAbs ≤ C_coeff := by
          have := abs_le.mpr (Finset.mem_Icc.mp hcI)
          have h1 : (c.natAbs : ℤ) ≤ (C_coeff : ℤ) := by simpa [Int.natCast_natAbs] using this
          exact_mod_cast h1
        have hc_abs_pos : 1 ≤ c.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcne)
        have hcU : IsTUnit T (c : ℚ) := by
          have habsU : IsTUnit T ((c.natAbs : ℕ) : ℚ) := hT_unit c.natAbs (by
            simp only [NatPool, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
            exact Or.inr (Or.inr ⟨hc_abs_pos, hc_abs_le⟩))
          rcases Int.natAbs_eq c with h | h
          · rw [h, Int.cast_natCast]; exact habsU
          · rw [h, Int.cast_neg, Int.cast_natCast]; exact isTUnit_neg habsU
        have hgU : IsTUnit T (g : ℚ) := hT_unit g (by
          simp only [NatPool, Finset.mem_insert, Finset.mem_union]
          rcases Finset.mem_insert.mp hg with rfl | hgS
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inl hgS)))
        have hgpow : ∀ n : ℕ, IsTUnit T ((g : ℚ) ^ n) := fun n => by
          induction n with
          | zero => simpa using isTUnit_one T
          | succ n ih => rw [pow_succ]; exact isTUnit_mul ih hgU
        exact isTUnit_mul hcU (hgpow q)
    have hy_bd : ∀ k ∈ Active, |(y k : ℝ)| ≤ (C_coeff : ℝ) * (B : ℝ) ^ K := by
      intro k hk
      by_cases hkk0 : k = k₀
      · subst hkk0; rw [hy0_eq, Int.cast_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        have hlt_Br : (A_r + u₁) + D_top < B_r := by
          dsimp only [L''_r, L'_r] at hu₁_lt'
          omega
        have hrn := nat_pow_lt_div_of_lt_ceil_sub hB2 hr2 K D_top (A_r + u₁) hlt_Br
        have hle1 : (r : ℝ) ^ (A_r + u₁) ≤ (B : ℝ) ^ K :=
          le_trans hrn.le (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_pow D_top 2 (by norm_num)))
        have htC : (t : ℝ) ≤ (C_coeff : ℝ) := by exact_mod_cast le_trans ht1.2 (le_max_left _ _)
        push_cast
        exact mul_le_mul htC hle1 (by positivity) (by positivity)
      · have hk0 : k.1 ≠ 0 := fun h => hkk0 (Fin.ext h)
        dsimp [y]; rw [dif_neg hk0]
        by_cases hodd : k.1 % 2 = 1
        · let i : Fin s := ⟨(k.1 - 1) / 2, by have := k.2; omega⟩
          rw [if_pos hodd]
          change |((P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) : ℤ) : ℝ)| ≤ (C_coeff : ℝ) * (B : ℝ) ^ K
          rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
          have hℓ : |(P.ℓ i : ℝ)| ≤ (C_coeff : ℝ) := by
            have hℓ' : (P.ℓ i).natAbs ≤ C_coeff :=
              le_trans (P.good_step i).2 (le_trans (le_max_left L_freq M_max) (le_max_right T_max _))
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hℓ'
          have hQ : (Qscale B (b (P.j i)) (P.j i) : ℝ) ≤ (B : ℝ) ^ K := by
            have h1 := Qscale_le B (b (P.j i)) (P.j i) (by omega)
            have h2 : B ^ (P.j i - 1) ≤ B ^ K := Nat.pow_le_pow_right (by omega) (by have := hj_le i; omega)
            exact_mod_cast le_trans h1 h2
          exact mul_le_mul hℓ hQ (Nat.cast_nonneg _) (by positivity)
        · let i : Fin s := ⟨(k.1 - 2) / 2, by have := k.2; omega⟩
          rw [if_neg hodd]
          change |((M i * (B ^ (P.j i - 1) : ℤ) : ℤ) : ℝ)| ≤ (C_coeff : ℝ) * (B : ℝ) ^ K
          rw [Int.cast_mul, abs_mul, Int.cast_pow, Int.cast_natCast,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ (P.j i - 1))]
          have hM : |(M i : ℝ)| ≤ (C_coeff : ℝ) := by
            have hM' : (M i).natAbs ≤ C_coeff :=
              le_trans (hM_bd i) (le_trans (le_max_right L_freq M_max) (le_max_right T_max _))
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hM'
          have hBk : (B : ℝ) ^ (P.j i - 1) ≤ (B : ℝ) ^ K := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ B) (by have := hj_le i; omega)
          exact mul_le_mul hM hBk (by positivity) (by positivity)
    -- Step A vs B: show there MUST exist `I ⊆ Active` with `k₀ ∈ I` and `∑ k ∈ I, y k = 0`!
    have hhi : |(∑ k ∈ Active, (y k : ℝ))| ≤ ((8 / δ) + 1) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) := by
      have hsumR : (∑ k ∈ Active, (y k : ℝ)) = (P.ζ (Fin.last s) : ℝ) + (t : ℝ) * (r : ℝ) ^ (A_r + u₂) := by
        have : ∑ k ∈ Active, y k = P.ζ (Fin.last s) + (t : ℤ) * (r ^ (A_r + u₂) : ℤ) := by
          rw [hsum_act, hsum_y]
        exact_mod_cast this
      rw [hsumR]
      have hy0R : (y k₀ : ℝ) = (t : ℝ) * (r : ℝ) ^ (A_r + u₁) := by exact_mod_cast hy0_eq
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1.1
      have hpart1 : |(P.ζ (Fin.last s) : ℝ)| ≤ (8 / δ) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) := by
        have hBK0 := nat_pow_le_of_ceil_logb hB2 hr2 K₀
        have hr_u1 : (r : ℝ) ^ (A_r : ℝ) ≤ (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (r : ℝ) ^ (A_r + u₁) := by
          have h1 : (A_r : ℝ) ≤ -ε₁ * (L''_r : ℝ) + ((A_r + u₁ : ℕ) : ℝ) := by push_cast; linarith
          calc (r : ℝ) ^ (A_r : ℝ) ≤ (r : ℝ) ^ (-ε₁ * (L''_r : ℝ) + ((A_r + u₁ : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hr1.le h1
            _ = (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (r : ℝ) ^ (A_r + u₁) := by
                rw [Real.rpow_add (by positivity), Real.rpow_natCast]
        calc |(P.ζ (Fin.last s) : ℝ)| ≤ (8 / δ) * (B : ℝ) ^ K₀ := hζs_lt.le
          _ ≤ (8 / δ) * (r : ℝ) ^ A_r := mul_le_mul_of_nonneg_left hBK0 (by positivity)
          _ = (8 / δ) * (r : ℝ) ^ (A_r : ℝ) := by rw [Real.rpow_natCast]
          _ ≤ (8 / δ) * ((r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (r : ℝ) ^ (A_r + u₁)) :=
              mul_le_mul_of_nonneg_left hr_u1 (by positivity)
          _ ≤ (8 / δ) * ((r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * ((t : ℝ) * (r : ℝ) ^ (A_r + u₁))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact le_mul_of_one_le_left (by positivity) ht_ge1
          _ = (8 / δ) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) := by rw [hy0R]; ring
      have hpart2 : |(t : ℝ) * (r : ℝ) ^ (A_r + u₂)| ≤ (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) := by
        rw [abs_of_nonneg (by positivity), hy0R]
        have h1 : ((A_r + u₂ : ℕ) : ℝ) ≤ -ε₁ * (L''_r : ℝ) + ((A_r + u₁ : ℕ) : ℝ) := by push_cast; linarith
        have hr_u2 : (r : ℝ) ^ (A_r + u₂) ≤ (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (r : ℝ) ^ (A_r + u₁) := by
          calc (r : ℝ) ^ (A_r + u₂) = (r : ℝ) ^ ((A_r + u₂ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (r : ℝ) ^ (-ε₁ * (L''_r : ℝ) + ((A_r + u₁ : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hr1.le h1
            _ = (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (r : ℝ) ^ (A_r + u₁) := by
                rw [Real.rpow_add (by positivity), Real.rpow_natCast]
        calc (t : ℝ) * (r : ℝ) ^ (A_r + u₂)
            ≤ (t : ℝ) * ((r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (r : ℝ) ^ (A_r + u₁)) :=
              mul_le_mul_of_nonneg_left hr_u2 (by positivity)
          _ = (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * ((t : ℝ) * (r : ℝ) ^ (A_r + u₁)) := by ring
      calc |(P.ζ (Fin.last s) : ℝ) + (t : ℝ) * (r : ℝ) ^ (A_r + u₂)|
          ≤ |(P.ζ (Fin.last s) : ℝ)| + |(t : ℝ) * (r : ℝ) ^ (A_r + u₂)| := abs_add_le _ _
        _ ≤ (8 / δ) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) +
            (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) := add_le_add hpart1 hpart2
        _ = ((8 / δ) + 1) * (r : ℝ) ^ (-ε₁ * (L''_r : ℝ)) * (y k₀ : ℝ) := by ring
    have hex_zero : ∃ I : Finset (Fin (1 + 2 * s)), I ⊆ Active ∧ k₀ ∈ I ∧ ∑ k ∈ I, y k = 0 := by
      refine bad_u1_exists_zero_subset hs_lt hr2 hL''_ge_LEv hδ0 hρ0 hε₁_pos rfl hη_pos hCEv_pos
        hC_coeff_pos hLEv_ineq ?_ hk₀_act hy0_pos hy_unit ?_ hhi
      · intro m hm x hxU hxnd
        have hCEv_le : C_Ev ≤ C_ev_fn m hm :=
          Finset.inf'_le (fun a : {m // m ∈ Finset.Icc 1 (1 + 2 * J)} => C_ev_fn a.1 a.2)
            (Finset.mem_attach _ ⟨m, hm⟩)
        have hnn : 0 ≤ (⨆ i, |(x i : ℝ)|) ^ (1 - η) := by
          have : 0 ≤ ⨆ i, |(x i : ℝ)| := by
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            exact le_trans (abs_nonneg _)
              (le_ciSup (f := fun i : Fin m => |(x i : ℝ)|) (Set.finite_range _).bddAbove ⟨0, by omega⟩)
          exact Real.rpow_nonneg this _
        exact le_trans (mul_le_mul_of_nonneg_right hCEv_le hnn) (hC_ev_bd m hm x hxU hxnd)
      · intro k hk
        exact le_trans (hy_bd k hk) (mul_le_mul_of_nonneg_left hBK_le_rpow (by positivity))
    -- Subcase A: take a MINIMAL subset `I ⊆ Active` with `k₀ ∈ I` and `∑ k ∈ I, y k = 0`!
    refine bad_u1_minimal_zero_to_rat hs_lt ?_ hk₀_act hy0_eq hy0_pos hterm_shape hy_unit hex_zero
    intro m hm z hzU hzSum hzNd hmpos
    refine Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨z, hzU, hzSum, hzNd, hmpos, rfl⟩
  -- Map each `u₁ ∈ BadU` to its witnessing `(z₀, c, g) ∈ RatSet_U × Icc(-C_coeff, C_coeff) × insert B S_fin`
  -- and prove injectivity via `multIndep_pow_eq_imp_eq`!
  let Target := RatSet_U ×ˢ (Finset.Icc (-(C_coeff : ℤ)) (C_coeff : ℤ)) ×ˢ (insert B S_fin)
  have hTarget_card : Target.card = C_bad := by
    dsimp [Target, C_bad]
    rw [Finset.card_product, Finset.card_product]
    have hIcc_card : (Finset.Icc (-(C_coeff : ℤ)) (C_coeff : ℤ)).card = 2 * C_coeff + 1 := by
      rw [Int.card_Icc]; omega
    rw [hIcc_card]; ring
  rw [← hTarget_card]
  have hchoose : ∀ u₁ : ℕ, u₁ ∈ BadU →
      ∃ p : ℚ × ℤ × ℕ, p ∈ Target ∧ p.2.1 ≠ 0 ∧
        ∃ q : ℕ, p.1 = (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q / (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁)) := by
    intro u₁ hu₁
    obtain ⟨z₀, hz₀, c, hc, hcne, g, hg, q, heq⟩ := hSubA u₁ hu₁
    exact ⟨(z₀, c, g), Finset.mem_product.mpr ⟨hz₀, Finset.mem_product.mpr ⟨hc, hg⟩⟩, hcne, q, heq⟩
  let f : ℕ → ℚ × ℤ × ℕ := fun u₁ =>
    if h : u₁ ∈ BadU then Classical.choose (hchoose u₁ h) else (0, 0, 0)
  refine Finset.card_le_card_of_injOn f (fun u₁ hu₁ => ?_) (fun u₁ hu₁ u₁' hu₁' heq => ?_)
  · have hu₁' : u₁ ∈ BadU := Finset.mem_coe.mp hu₁
    dsimp [f]; rw [dif_pos hu₁']; exact Finset.mem_coe.mpr (Classical.choose_spec (hchoose u₁ hu₁')).1
  · have hu₁m : u₁ ∈ BadU := Finset.mem_coe.mp hu₁
    have hu₁'m : u₁' ∈ BadU := Finset.mem_coe.mp hu₁'
    dsimp [f] at heq; rw [dif_pos hu₁m, dif_pos hu₁'m] at heq
    obtain ⟨hmem1, hcne, q₁, hq₁⟩ := Classical.choose_spec (hchoose u₁ hu₁m)
    obtain ⟨_, _, q₂, hq₂⟩ := Classical.choose_spec (hchoose u₁' hu₁'m)
    rw [← heq] at hq₂
    set p := Classical.choose (hchoose u₁ hu₁m)
    have hg_mem : p.2.2 ∈ insert B S_fin := (Finset.mem_product.mp (Finset.mem_product.mp hmem1).2).2
    have hg2 : 2 ≤ p.2.2 := by
      rcases Finset.mem_insert.mp hg_mem with h | h
      · omega
      · exact hS_ge2 _ h
    have hind : ¬ MultDependent r p.2.2 := hIndep r hr p.2.2 hg_mem
    have hEqQ : (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₁ / (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁)) =
        (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₂ / (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁')) := hq₁.symm.trans hq₂
    have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcQ : (p.2.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcne
    have hden1 : -(t : ℚ) * (r : ℚ) ^ (A_r + u₁) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr htQ) (pow_ne_zero _ hrQ)
    have hden2 : -(t : ℚ) * (r : ℚ) ^ (A_r + u₁') ≠ 0 := mul_ne_zero (neg_ne_zero.mpr htQ) (pow_ne_zero _ hrQ)
    have hcross : (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₁ * (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁')) =
        (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₂ * (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁)) :=
      (div_eq_div_iff hden1 hden2).mp hEqQ
    have hpowQ : (p.2.2 : ℚ) ^ q₁ * (r : ℚ) ^ u₁' = (p.2.2 : ℚ) ^ q₂ * (r : ℚ) ^ u₁ := by
      have hfac : (p.2.1 : ℚ) * (-(t : ℚ)) * (r : ℚ) ^ A_r ≠ 0 :=
        mul_ne_zero (mul_ne_zero hcQ (neg_ne_zero.mpr htQ)) (pow_ne_zero _ hrQ)
      apply mul_left_cancel₀ hfac
      calc (p.2.1 : ℚ) * -(t : ℚ) * (r : ℚ) ^ A_r * ((p.2.2 : ℚ) ^ q₁ * (r : ℚ) ^ u₁')
          = (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₁ * (-(t : ℚ) * ((r : ℚ) ^ A_r * (r : ℚ) ^ u₁')) := by ring
        _ = (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₁ * (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁')) := by rw [← pow_add]
        _ = (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₂ * (-(t : ℚ) * (r : ℚ) ^ (A_r + u₁)) := hcross
        _ = (p.2.1 : ℚ) * (p.2.2 : ℚ) ^ q₂ * (-(t : ℚ) * ((r : ℚ) ^ A_r * (r : ℚ) ^ u₁)) := by rw [pow_add]
        _ = (p.2.1 : ℚ) * -(t : ℚ) * (r : ℚ) ^ A_r * ((p.2.2 : ℚ) ^ q₂ * (r : ℚ) ^ u₁) := by ring
    have hpowN : p.2.2 ^ q₁ * r ^ u₁' = p.2.2 ^ q₂ * r ^ u₁ := by exact_mod_cast hpowQ
    exact multIndep_pow_eq_imp_eq hr2 hg2 hind hpowN

/-! ### 4. Main Finite-Stage Selection Theorem (`S ≠ ∅`, `R ≠ ∅`) -/

/-- Proposition 5.1' (Proportional-Step Finite-Stage Selection):
Given `B ≥ 10^7`, finite `S_fin`, finite nonempty `R_fin` (pairwise multiplicatively independent
from `insert B S_fin`), `T_max ≥ 1`, `ε ∈ (0, 1)`, `ρ ∈ (0, 1)`, there exists `K_min ≥ 2` such
that for every `K₀ ≥ K_min`, `(ρ/2) K₀ ≤ ΔK ≤ ρ K₀`, every `a₀ : ℤ`, and every schedule `b`
taking values in `S_fin`, there exist TWO non-adjacent surviving depth-`(K₀ + ΔK)` children
`m₀, m₁ < B^ΔK` (`m₀ / B^(ΔK - 1) + 2 ≤ m₁ / B^(ΔK - 1)`, `treePmf > 0`) on whose closed
intervals `[x_{m_i}, x_{m_i} + B^{-(K₀ + ΔK)}]` ALL Weyl sums `(r ∈ R_fin, 1 ≤ t ≤ T_max)`
over `[A_r, B_r)` have norm `< ε`. -/
theorem finite_stage_good_children {B : ℕ} (hB : 10 ^ 7 ≤ B) {S_fin R_fin : Finset ℕ}
    (hS_ge2 : ∀ s ∈ S_fin, 2 ≤ s) (hR_ne : R_fin.Nonempty) (hR_ge2 : ∀ r ∈ R_fin, 2 ≤ r)
    (hIndep : ∀ r ∈ R_fin, ∀ g ∈ insert B S_fin, ¬ MultDependent r g)
    {T_max : ℕ} (hT_max : 1 ≤ T_max)
    {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ K_min : ℕ, 2 ≤ K_min ∧
      ∀ (K₀ ΔK : ℕ) (a₀ : ℤ) (b : ℕ → ℕ),
        K_min ≤ K₀ →
        (ρ / 2) * (K₀ : ℝ) ≤ (ΔK : ℝ) → (ΔK : ℝ) ≤ ρ * (K₀ : ℝ) →
        (∀ k, b k ∈ S_fin) →
        ∃ m₀ m₁ : ℕ, m₀ < B ^ ΔK ∧ m₁ < B ^ ΔK ∧
          m₀ / B ^ (ΔK - 1) + 2 ≤ m₁ / B ^ (ΔK - 1) ∧
          0 < treePmf B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) ΔK m₀ ∧
          0 < treePmf B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) ΔK m₁ ∧
          ∀ m ∈ ({m₀, m₁} : Finset ℕ),
            ∀ x ∈ Set.Icc ((a₀ : ℝ) / (B : ℝ) ^ K₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + ΔK))
                          ((a₀ : ℝ) / (B : ℝ) ^ K₀ + ((m : ℝ) + 1) / (B : ℝ) ^ (K₀ + ΔK)),
              ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max,
                ‖(∑ n ∈ Finset.Ico ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
                    ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊,
                  e ((t : ℝ) * (r : ℝ) ^ n * x)) /
                  (((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
                    ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) : ℂ)‖ < ε := by
  classical
  have hB2 : 2 ≤ B := by omega
  have hB100 : 100 ≤ B := by omega
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  let C_rt : ℝ := (R_fin.card : ℝ) * (T_max : ℝ)
  have hCrt_pos : 0 < C_rt := mul_pos (by exact_mod_cast hR_ne.card_pos) (by positivity)
  have hCrt_ge1 : 1 ≤ C_rt := by
    have h1 : (1 : ℝ) ≤ (R_fin.card : ℝ) := by exact_mod_cast hR_ne.card_pos
    have h2 : (1 : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast hT_max
    nlinarith
  let δ : ℝ := ε ^ 2 / (100 * C_rt)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  -- Choose `D_top` so `2 * π * T_max / 2^D_top ≤ ε / 4` and `2 * T_max ≤ 2^D_top`
  have hD_ex : ∃ D_top : ℕ, 2 * T_max ≤ 2 ^ D_top ∧
      2 * Real.pi * (T_max : ℝ) / (2 : ℝ) ^ D_top ≤ ε / 4 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * Real.pi * (T_max : ℝ) / ε)
    refine ⟨max N (2 * T_max), ?_, ?_⟩
    · exact le_trans (le_max_right N (2 * T_max)) (Nat.lt_two_pow_self.le)
    · have hpow_ge : (max N (2 * T_max) : ℝ) ≤ (2 : ℝ) ^ (max N (2 * T_max)) := by
        exact_mod_cast Nat.lt_two_pow_self.le
      have hgt : 8 * Real.pi * (T_max : ℝ) / ε < (2 : ℝ) ^ (max N (2 * T_max)) :=
        lt_of_lt_of_le (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N (2 * T_max))) hpow_ge
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)]
      have h1 := (div_lt_iff₀ hε0).mp hgt
      linarith
  obtain ⟨D_top, hD_top, hD_pert⟩ := hD_ex
  obtain ⟨C_bad, K_min_ev, hKev2, hBad_card⟩ :=
    bad_u1_card_le hB hS_ge2 hR_ge2 hIndep hT_max hD_top hδ0 hδ1 hρ0 hρ1
  -- Lower bound `logb r B ≥ c_log > 0` across `r ∈ R_fin`
  let c_log : ℝ := R_fin.inf' hR_ne (fun r => Real.logb (r : ℝ) (B : ℝ))
  have hc_log_pos : 0 < c_log := by
    rw [Finset.lt_inf'_iff]; intro r hr
    exact Real.logb_pos (by exact_mod_cast (by have := hR_ge2 r hr; omega : 1 < r)) hB1
  -- Choose `L_min` big enough for all `1 / L''_r` terms and tail `D_top / L'_r ≤ ε / 4`
  obtain ⟨L_min_raw, hL_min_raw⟩ :=
    exists_nat_gt (max (max (40 / δ) (16 * (C_bad : ℝ) / δ)) (4 * (D_top : ℝ) / ε))
  let L_min : ℕ := max L_min_raw (2 * D_top + 10)
  obtain ⟨K_min_raw, hK_min_raw⟩ := exists_nat_gt ((4 * ((L_min + D_top + 2 : ℕ) : ℝ)) / (ρ * c_log))
  obtain ⟨K_min_step, hK_min_step⟩ := exists_nat_gt (2 / ρ)
  let K_min : ℕ := max (max K_min_ev K_min_raw) (max K_min_step 2)
  refine ⟨K_min, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro K₀ ΔK a₀ b hK₀ hΔK_lo hΔK_hi hb
  have hK₀_ev : K_min_ev ≤ K₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK₀
  have hΔK_ge1 : 1 ≤ ΔK := by
    have hKgt : 2 / ρ < (K₀ : ℝ) := lt_of_lt_of_le hK_min_step
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK₀)
    have h1 : 1 < (ρ / 2) * (K₀ : ℝ) := by
      have := (div_lt_iff₀ hρ0).mp hKgt; linarith
    have h2 : (1 : ℝ) < (ΔK : ℝ) := lt_of_lt_of_le h1 hΔK_lo
    exact_mod_cast h2.le
  have hb2 : ∀ k, 2 ≤ b k := fun k => hS_ge2 (b k) (hb k)
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  -- Step 1: For each `r ∈ R_fin`, `t ∈ Icc 1 T_max`, bound `L²` expectation of `‖S_m(r, t)‖ / L'_r` by `δ`!
  let x_pt : ℕ → ℝ := fun m => x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + ΔK)
  let A_fn : ℕ → ℕ := fun r => ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
  let B_fn : ℕ → ℕ := fun r => ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
  let L'_fn : ℕ → ℕ := fun r => B_fn r - A_fn r
  let L''_fn : ℕ → ℕ := fun r => L'_fn r - D_top
  let S_sum : ℕ → ℕ → ℕ → ℂ := fun r t m =>
    ∑ u ∈ Finset.range (L''_fn r), e ((t : ℝ) * (r : ℝ) ^ (A_fn r + u) * x_pt m)
  have hL''_large : ∀ r ∈ R_fin, L_min ≤ L''_fn r := by
    intro r hr
    have hlog_ge : c_log ≤ Real.logb (r : ℝ) (B : ℝ) := Finset.inf'_le _ hr
    have hlog_pos : 0 < Real.logb (r : ℝ) (B : ℝ) := lt_of_lt_of_le hc_log_pos hlog_ge
    have hKgt : (4 * ((L_min + D_top + 2 : ℕ) : ℝ)) / (ρ * c_log) < (K₀ : ℝ) :=
      lt_of_lt_of_le hK_min_raw (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK₀)
    have h1 : 4 * ((L_min + D_top + 2 : ℕ) : ℝ) < (K₀ : ℝ) * (ρ * c_log) :=
      (div_lt_iff₀ (mul_pos hρ0 hc_log_pos)).mp hKgt
    have h2 : (ρ / 2) * (K₀ : ℝ) * c_log ≤ (ΔK : ℝ) * Real.logb (r : ℝ) (B : ℝ) :=
      mul_le_mul hΔK_lo hlog_ge hc_log_pos.le (by positivity)
    have hAB : A_fn r ≤ B_fn r := Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right K₀ ΔK) hlog_pos.le)
    have hB_ge : ((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ) ≤ (B_fn r : ℝ) := Nat.le_ceil _
    have hA_lt : (A_fn r : ℝ) < (K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsub1 : (L'_fn r : ℝ) = (B_fn r : ℝ) - (A_fn r : ℝ) := Nat.cast_sub hAB
    have hL'_gt : ((L_min + D_top : ℕ) : ℝ) < (L'_fn r : ℝ) := by push_cast at hB_ge h1 ⊢; linarith
    have hL'_geN : L_min + D_top ≤ L'_fn r := by exact_mod_cast hL'_gt.le
    dsimp only [L''_fn]; omega
  have hL2_rt : ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max,
      ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m *
        (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 ≤ δ := by
    intro r hr t ht
    have hL''_ge : L_min ≤ L''_fn r := hL''_large r hr
    have hL''_pos : (0 : ℝ) < (L''_fn r : ℝ) := by exact_mod_cast (by omega : 0 < L''_fn r)
    have hL'_ge_L'' : (L''_fn r : ℝ) ≤ (L'_fn r : ℝ) := by exact_mod_cast Nat.sub_le (L'_fn r) D_top
    have hL'_pos : (0 : ℝ) < (L'_fn r : ℝ) := lt_of_lt_of_le hL''_pos hL'_ge_L''
    have hw_sum := treePmf_sum_one hB100 hb2 K₀ x₀ ΔK
    have hexp := L2_expand_discrete hw_sum x_pt r t (A_fn r) (L''_fn r)
    -- Bound the double sum `∑ u₁ < L'', ∑ u₂ < u₁, ‖Zchar ...‖` by splitting into Groups 1, 2, 3!
    let ε₁ : ℝ := δ / 16
    let BadU := (Finset.range (L''_fn r)).filter fun u₁ : ℕ =>
      ε₁ * (L''_fn r : ℝ) ≤ (u₁ : ℝ) ∧
      ∃ u₂ : ℕ, u₂ < u₁ ∧ (u₂ : ℝ) ≤ (u₁ : ℝ) - ε₁ * (L''_fn r : ℝ) ∧
        δ / 4 ≤ ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖
    have hBad_le : BadU.card ≤ C_bad := hBad_card K₀ ΔK a₀ b hK₀_ev hΔK_lo hΔK_hi hb r hr t ht
    have hZ_le1 : ∀ ζ : ℤ, ‖Zchar B b K₀ x₀ ΔK ζ‖ ≤ 1 := fun ζ => norm_Zchar_le_one hB100 hb2 K₀ x₀ ΔK ζ
    have hrow_bd : ∀ u₁ ∈ Finset.range (L''_fn r),
        ∑ u₂ ∈ Finset.range u₁,
          ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ ≤
        (if (u₁ : ℝ) < ε₁ * (L''_fn r : ℝ) ∨ u₁ ∈ BadU then (L''_fn r : ℝ)
         else (ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4)) := by
      intro u₁ hu₁
      have hu₁_lt : u₁ < L''_fn r := Finset.mem_range.mp hu₁
      split_ifs with hcase
      · calc ∑ u₂ ∈ Finset.range u₁,
              ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖
            ≤ ∑ _u₂ ∈ Finset.range u₁, (1 : ℝ) := Finset.sum_le_sum fun u₂ _ => hZ_le1 _
          _ = (u₁ : ℝ) := by simp
          _ ≤ (L''_fn r : ℝ) := by exact_mod_cast hu₁_lt.le
      · push Not at hcase
        let S_close := (Finset.range u₁).filter (fun u₂ : ℕ => (u₁ : ℝ) - ε₁ * (L''_fn r : ℝ) < (u₂ : ℝ))
        let S_far := (Finset.range u₁).filter (fun u₂ : ℕ => (u₂ : ℝ) ≤ (u₁ : ℝ) - ε₁ * (L''_fn r : ℝ))
        have hsp : ∑ u₂ ∈ Finset.range u₁,
            ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ =
            (∑ u₂ ∈ S_close,
              ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖) +
            (∑ u₂ ∈ S_far,
              ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖) := by
          simpa [S_close, S_far, not_lt] using
            (Finset.sum_filter_add_sum_filter_not (Finset.range u₁)
              (fun u₂ : ℕ => (u₁ : ℝ) - ε₁ * (L''_fn r : ℝ) < (u₂ : ℝ)) _).symm
        rw [hsp]
        have hclose_card : (S_close.card : ℝ) ≤ ε₁ * (L''_fn r : ℝ) + 1 := by
          let lo : ℕ := ⌊(u₁ : ℝ) - ε₁ * (L''_fn r : ℝ)⌋₊
          have hsub : S_close ⊆ Finset.Ico lo u₁ := by
            intro u₂ hu₂
            have h1 := Finset.mem_filter.mp hu₂
            rw [Finset.mem_Ico]
            refine ⟨?_, Finset.mem_range.mp h1.1⟩
            exact Nat.floor_le_of_le h1.2.le
          have hle1 : S_close.card ≤ u₁ - lo := by
            simpa [Nat.card_Ico] using Finset.card_le_card hsub
          have hlo_le : lo ≤ u₁ := Nat.floor_le_of_le (by linarith [show 0 ≤ ε₁ * (L''_fn r : ℝ) by positivity])
          have hlo_gt : (u₁ : ℝ) - ε₁ * (L''_fn r : ℝ) - 1 < (lo : ℝ) := by
            have := Nat.lt_floor_add_one ((u₁ : ℝ) - ε₁ * (L''_fn r : ℝ)); linarith
          have hsubR : ((u₁ - lo : ℕ) : ℝ) = (u₁ : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le
          have hleR : (S_close.card : ℝ) ≤ ((u₁ - lo : ℕ) : ℝ) := by exact_mod_cast hle1
          linarith
        have hclose_bd : ∑ u₂ ∈ S_close,
            ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ ≤
            ε₁ * (L''_fn r : ℝ) + 1 := by
          calc _ ≤ ∑ _u₂ ∈ S_close, (1 : ℝ) := Finset.sum_le_sum fun _ _ => hZ_le1 _
            _ = (S_close.card : ℝ) := by simp
            _ ≤ ε₁ * (L''_fn r : ℝ) + 1 := hclose_card
        have hfar_bd : ∑ u₂ ∈ S_far,
            ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ ≤
            (L''_fn r : ℝ) * (δ / 4) := by
          have hpt : ∀ u₂ ∈ S_far,
              ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ ≤ δ / 4 := by
            intro u₂ hu₂
            have h1 := Finset.mem_filter.mp hu₂
            by_contra hgt; push Not at hgt
            exact hcase.2 (Finset.mem_filter.mpr ⟨hu₁, hcase.1, u₂, Finset.mem_range.mp h1.1, h1.2, hgt.le⟩)
          calc _ ≤ ∑ _u₂ ∈ S_far, (δ / 4) := Finset.sum_le_sum hpt
            _ = (S_far.card : ℝ) * (δ / 4) := by simp [nsmul_eq_mul]
            _ ≤ (L''_fn r : ℝ) * (δ / 4) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have : S_far.card ≤ u₁ := by
                  simpa [Finset.card_range] using Finset.card_le_card (show S_far ⊆ Finset.range u₁ from Finset.filter_subset _ _)
                exact_mod_cast le_trans this hu₁_lt.le
        exact add_le_add hclose_bd hfar_bd
    -- Sum `hrow_bd` over `u₁ ∈ range (L''_fn r)`
    let SmallU := (Finset.range (L''_fn r)).filter (fun u₁ : ℕ => (u₁ : ℝ) < ε₁ * (L''_fn r : ℝ))
    have hSmall_card : (SmallU.card : ℝ) ≤ ε₁ * (L''_fn r : ℝ) + 1 := by
      have hsub : SmallU ⊆ Finset.range (⌊ε₁ * (L''_fn r : ℝ)⌋₊ + 1) := by
        intro u₁ hu₁
        have hlt := (Finset.mem_filter.mp hu₁).2
        rw [Finset.mem_range]
        have : u₁ ≤ ⌊ε₁ * (L''_fn r : ℝ)⌋₊ := Nat.le_floor hlt.le
        omega
      have h1 : SmallU.card ≤ ⌊ε₁ * (L''_fn r : ℝ)⌋₊ + 1 := by simpa using Finset.card_le_card hsub
      have h2 : (⌊ε₁ * (L''_fn r : ℝ)⌋₊ : ℝ) ≤ ε₁ * (L''_fn r : ℝ) := Nat.floor_le (by positivity)
      have h1R : (SmallU.card : ℝ) ≤ (⌊ε₁ * (L''_fn r : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hdouble_bd : ∑ u₁ ∈ Finset.range (L''_fn r), ∑ u₂ ∈ Finset.range u₁,
        ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ ≤
        (SmallU.card : ℝ) * (L''_fn r : ℝ) + (BadU.card : ℝ) * (L''_fn r : ℝ) +
          (L''_fn r : ℝ) * ((ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4)) := by
      have hpt : ∀ u₁ ∈ Finset.range (L''_fn r),
          (if (u₁ : ℝ) < ε₁ * (L''_fn r : ℝ) ∨ u₁ ∈ BadU then (L''_fn r : ℝ)
           else (ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4)) ≤
          (if u₁ ∈ SmallU then (L''_fn r : ℝ) else 0) +
          (if u₁ ∈ BadU then (L''_fn r : ℝ) else 0) +
          ((ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4)) := by
        intro u₁ hu₁
        have hpos1 : 0 ≤ (L''_fn r : ℝ) := hL''_pos.le
        have hpos2 : 0 ≤ (ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4) := by positivity
        by_cases h1 : (u₁ : ℝ) < ε₁ * (L''_fn r : ℝ)
        · have hsm : u₁ ∈ SmallU := Finset.mem_filter.mpr ⟨hu₁, h1⟩
          rw [if_pos (Or.inl h1), if_pos hsm]
          split_ifs <;> linarith
        · by_cases h2 : u₁ ∈ BadU
          · rw [if_pos (Or.inr h2), if_pos h2]
            split_ifs <;> linarith
          · rw [if_neg (by tauto), if_neg h2]
            split_ifs <;> linarith
      calc _ ≤ ∑ u₁ ∈ Finset.range (L''_fn r),
              ((if u₁ ∈ SmallU then (L''_fn r : ℝ) else 0) +
               (if u₁ ∈ BadU then (L''_fn r : ℝ) else 0) +
               ((ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4))) :=
            Finset.sum_le_sum fun u₁ hu₁ => le_trans (hrow_bd u₁ hu₁) (hpt u₁ hu₁)
        _ = (∑ u₁ ∈ Finset.range (L''_fn r), if u₁ ∈ SmallU then (L''_fn r : ℝ) else 0) +
            (∑ u₁ ∈ Finset.range (L''_fn r), if u₁ ∈ BadU then (L''_fn r : ℝ) else 0) +
            (∑ _u₁ ∈ Finset.range (L''_fn r), ((ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (SmallU.card : ℝ) * (L''_fn r : ℝ) + (BadU.card : ℝ) * (L''_fn r : ℝ) +
            (L''_fn r : ℝ) * ((ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4)) := by
            have hS_sub : SmallU ⊆ Finset.range (L''_fn r) := Finset.filter_subset _ _
            have hB_sub : BadU ⊆ Finset.range (L''_fn r) := Finset.filter_subset _ _
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hB_sub]
            simp [nsmul_eq_mul]; ring
    -- Combine into `∑ w_m * ‖S_m‖^2 ≤ δ * (L''_fn r)^2 ≤ δ * (L'_fn r)^2`
    have hL''_gt40 : 40 / δ < (L''_fn r : ℝ) := by
      have h1 : 40 / δ < (L_min_raw : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hL_min_raw
      exact lt_of_lt_of_le h1 (by exact_mod_cast le_trans (le_max_left L_min_raw _) hL''_ge)
    have hL''_gtBad : 16 * (C_bad : ℝ) / δ < (L''_fn r : ℝ) := by
      have h1 : 16 * (C_bad : ℝ) / δ < (L_min_raw : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hL_min_raw
      exact lt_of_lt_of_le h1 (by exact_mod_cast le_trans (le_max_left L_min_raw _) hL''_ge)
    have h5_le : 5 * (L''_fn r : ℝ) ≤ (δ / 8) * (L''_fn r : ℝ) ^ 2 := by
      have h1 : 40 < (L''_fn r : ℝ) * δ := (div_lt_iff₀ hδ0).mp hL''_gt40
      have h2 := mul_le_mul_of_nonneg_right h1.le hL''_pos.le
      linarith [h2, show (L''_fn r : ℝ) * δ * (L''_fn r : ℝ) = δ * (L''_fn r : ℝ) ^ 2 by ring]
    have hBad_term : 2 * (BadU.card : ℝ) * (L''_fn r : ℝ) ≤ (δ / 8) * (L''_fn r : ℝ) ^ 2 := by
      have h1 : 16 * (C_bad : ℝ) < (L''_fn r : ℝ) * δ := (div_lt_iff₀ hδ0).mp hL''_gtBad
      have h2 : (BadU.card : ℝ) ≤ (C_bad : ℝ) := by exact_mod_cast hBad_le
      have h3 := mul_le_mul_of_nonneg_right h2 hL''_pos.le
      have h4 := mul_le_mul_of_nonneg_right h1.le hL''_pos.le
      linarith [h3, h4, show (L''_fn r : ℝ) * δ * (L''_fn r : ℝ) = δ * (L''_fn r : ℝ) ^ 2 by ring]
    have htot_L2 : ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * ‖S_sum r t m‖ ^ 2 ≤
        δ * (L''_fn r : ℝ) ^ 2 := by
      have h1 : (L''_fn r : ℝ) + 2 * ((SmallU.card : ℝ) * (L''_fn r : ℝ) + (BadU.card : ℝ) * (L''_fn r : ℝ) +
          (L''_fn r : ℝ) * ((ε₁ * (L''_fn r : ℝ) + 1) + (L''_fn r : ℝ) * (δ / 4))) ≤
          5 * (L''_fn r : ℝ) + 2 * (BadU.card : ℝ) * (L''_fn r : ℝ) +
          (4 * ε₁ + δ / 2) * (L''_fn r : ℝ) ^ 2 := by
        have hsm := mul_le_mul_of_nonneg_right hSmall_card hL''_pos.le
        linarith [hsm, show (L''_fn r : ℝ) + 2 * ((ε₁ * (L''_fn r : ℝ) + 1) * (L''_fn r : ℝ) +
            (BadU.card : ℝ) * (L''_fn r : ℝ) + (L''_fn r : ℝ) * ((ε₁ * (L''_fn r : ℝ) + 1) +
            (L''_fn r : ℝ) * (δ / 4))) = 5 * (L''_fn r : ℝ) + 2 * (BadU.card : ℝ) * (L''_fn r : ℝ) +
            (4 * ε₁ + δ / 2) * (L''_fn r : ℝ) ^ 2 by ring]
      have h2 : 4 * ε₁ + δ / 2 = 3 * δ / 4 := by dsimp [ε₁]; ring
      calc ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * ‖S_sum r t m‖ ^ 2
          ≤ (L''_fn r : ℝ) + 2 * ∑ u₁ ∈ Finset.range (L''_fn r), ∑ u₂ ∈ Finset.range u₁,
              ‖Zchar B b K₀ x₀ ΔK ((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)))‖ := hexp
        _ ≤ 5 * (L''_fn r : ℝ) + 2 * (BadU.card : ℝ) * (L''_fn r : ℝ) +
            (4 * ε₁ + δ / 2) * (L''_fn r : ℝ) ^ 2 := by linarith [hdouble_bd]
        _ ≤ (δ / 8) * (L''_fn r : ℝ) ^ 2 + (δ / 8) * (L''_fn r : ℝ) ^ 2 +
            (3 * δ / 4) * (L''_fn r : ℝ) ^ 2 := by rw [h2]; linarith
        _ = δ * (L''_fn r : ℝ) ^ 2 := by ring
    have hdiv_eq : ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 =
        (∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * ‖S_sum r t m‖ ^ 2) / (L'_fn r : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by rw [div_pow, mul_div_assoc]
    rw [hdiv_eq, div_le_iff₀ (pow_pos hL'_pos 2)]
    exact le_trans htot_L2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL''_pos.le hL'_ge_L'' 2) hδ0.le)
  -- Step 2: Markov inequality over `(r, t) ∈ R_fin × Icc 1 T_max`
  let GoodM := (Finset.range (B ^ ΔK)).filter fun m =>
    0 < treePmf B b K₀ x₀ ΔK m ∧
    ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max, ‖S_sum r t m‖ / (L'_fn r : ℝ) < ε / 2
  let BadM := (Finset.range (B ^ ΔK)).filter fun m =>
    ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)
  have hBadM_mass : ∑ m ∈ BadM, treePmf B b K₀ x₀ ΔK m ≤ 1 / 25 := by
    have hsum_all : ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max,
        ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 ≤
        ε ^ 2 / 100 := by
      calc _ ≤ ∑ _r ∈ R_fin, ∑ _t ∈ Finset.Icc 1 T_max, δ :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht => hL2_rt r hr t ht
        _ = C_rt * δ := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, C_rt]; ring
        _ = ε ^ 2 / 100 := by dsimp [δ]; field_simp [hCrt_pos.ne']
    have hmarkov : (ε / 2) ^ 2 * ∑ m ∈ BadM, treePmf B b K₀ x₀ ΔK m ≤
        ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max,
          ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := by
      have hswap' : ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max,
          ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 =
          ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m *
            ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max, (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := by
        trans ∑ r ∈ R_fin, ∑ m ∈ Finset.range (B ^ ΔK), ∑ t ∈ Finset.Icc 1 T_max,
            treePmf B b K₀ x₀ ΔK m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      rw [hswap', Finset.mul_sum]
      calc ∑ m ∈ BadM, (ε / 2) ^ 2 * treePmf B b K₀ x₀ ΔK m
          ≤ ∑ m ∈ BadM, treePmf B b K₀ x₀ ΔK m *
              ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max, (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            simp only [BadM, Finset.mem_filter] at hm
            obtain ⟨r, hr, t, ht, hge⟩ := hm.2
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (treePmf_nonneg hB100 hb2 K₀ x₀ ΔK m)
            have h1 : (ε / 2) ^ 2 ≤ (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hge 2
            have h2 : (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 ≤
                ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r t' m‖ / (L'_fn r : ℝ)) ^ 2 :=
              Finset.single_le_sum (f := fun t' => (‖S_sum r t' m‖ / (L'_fn r : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) ht
            have h3 : ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r t' m‖ / (L'_fn r : ℝ)) ^ 2 ≤
                ∑ r' ∈ R_fin, ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r' t' m‖ / (L'_fn r' : ℝ)) ^ 2 :=
              Finset.single_le_sum (f := fun r' => ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r' t' m‖ / (L'_fn r' : ℝ)) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr
            linarith
        _ ≤ ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m *
              ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max, (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by simp only [BadM, Finset.mem_filter] at hm; exact hm.1) (fun m _ _ =>
              mul_nonneg (treePmf_nonneg hB100 hb2 K₀ x₀ ΔK m)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcomb := le_trans hmarkov hsum_all
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    nlinarith
  have hGoodM_mass : 24 / 25 ≤ ∑ m ∈ GoodM, treePmf B b K₀ x₀ ΔK m := by
    let NotBadM := (Finset.range (B ^ ΔK)).filter (fun m => ¬ ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max,
      ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ))
    have hsplit : ∑ m ∈ Finset.range (B ^ ΔK), treePmf B b K₀ x₀ ΔK m =
        (∑ m ∈ BadM, treePmf B b K₀ x₀ ΔK m) + (∑ m ∈ NotBadM, treePmf B b K₀ x₀ ΔK m) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (B ^ ΔK))
        (fun m => ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ))
        (fun m => treePmf B b K₀ x₀ ΔK m)).symm
      have hB_eq : BadM = (Finset.range (B ^ ΔK)).filter (fun m => ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)) := by
        ext m; simp [BadM]
      have hN_eq : NotBadM = (Finset.range (B ^ ΔK)).filter (fun m => ¬ ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)) := by
        ext m; simp [NotBadM]
      rw [hB_eq, hN_eq]; exact h1
    have hpos_eq : ∑ m ∈ GoodM, treePmf B b K₀ x₀ ΔK m = ∑ m ∈ NotBadM, treePmf B b K₀ x₀ ΔK m := by
      refine Finset.sum_subset ?_ ?_
      · intro m hm
        simp only [GoodM, NotBadM, Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, fun ⟨r, hr, t, ht, hge⟩ => not_lt_of_ge hge (hm.2.2 r hr t ht)⟩
      · intro m hm hnot
        simp only [NotBadM, Finset.mem_filter] at hm
        have hgood : ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max, ‖S_sum r t m‖ / (L'_fn r : ℝ) < ε / 2 := by
          intro r hr t ht; by_contra hle; push Not at hle; exact hm.2 ⟨r, hr, t, ht, hle⟩
        have hle0 : ¬ 0 < treePmf B b K₀ x₀ ΔK m := fun hpos =>
          hnot (by simp only [GoodM, Finset.mem_filter]; exact ⟨hm.1, hpos, hgood⟩)
        exact le_antisymm (not_lt.mp hle0) (treePmf_nonneg hB100 hb2 K₀ x₀ ΔK m)
    rw [treePmf_sum_one hB100 hb2 K₀ x₀ ΔK] at hsplit
    linarith
  -- Step 3: Extract two good children `m₀, m₁ ∈ GoodM` with `m₀ / B^(ΔK - 1) + 2 ≤ m₁ / B^(ΔK - 1)`
  have hGoodM_ne : GoodM.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hGoodM_mass; norm_num at hGoodM_mass
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image GoodM (fun m => m / B ^ (ΔK - 1)) hGoodM_ne
  set d₀ := m₀ / B ^ (ΔK - 1)
  have hex_m₁ : ∃ m₁ ∈ GoodM, d₀ + 2 ≤ m₁ / B ^ (ΔK - 1) := by
    by_contra hnone; push Not at hnone
    have hsub : GoodM ⊆ ((Finset.range (B ^ ΔK)).filter (fun m => m / B ^ (ΔK - 1) = d₀)) ∪
        ((Finset.range (B ^ ΔK)).filter (fun m => m / B ^ (ΔK - 1) = d₀ + 1)) := by
      intro m hm
      have hge := hm₀_min m hm
      have hlt := hnone m hm
      have hm_rng : m ∈ Finset.range (B ^ ΔK) := by simp only [GoodM, Finset.mem_filter] at hm; exact hm.1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases heq : m / B ^ (ΔK - 1) = d₀
      · exact Or.inl ⟨hm_rng, heq⟩
      · exact Or.inr ⟨hm_rng, by omega⟩
    have hmass_le : ∑ m ∈ GoodM, treePmf B b K₀ x₀ ΔK m ≤ 2 / ((B : ℝ) - 12) := by
      calc ∑ m ∈ GoodM, treePmf B b K₀ x₀ ΔK m
          ≤ ∑ m ∈ ((Finset.range (B ^ ΔK)).filter (fun m => m / B ^ (ΔK - 1) = d₀)) ∪
              ((Finset.range (B ^ ΔK)).filter (fun m => m / B ^ (ΔK - 1) = d₀ + 1)),
              treePmf B b K₀ x₀ ΔK m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => treePmf_nonneg hB100 hb2 K₀ x₀ ΔK m)
        _ ≤ (∑ m ∈ (Finset.range (B ^ ΔK)).filter (fun m => m / B ^ (ΔK - 1) = d₀),
              treePmf B b K₀ x₀ ΔK m) +
            (∑ m ∈ (Finset.range (B ^ ΔK)).filter (fun m => m / B ^ (ΔK - 1) = d₀ + 1),
              treePmf B b K₀ x₀ ΔK m) :=
            finset_sum_union_le (fun m _ => treePmf_nonneg hB100 hb2 K₀ x₀ ΔK m)
        _ ≤ 1 / ((B : ℝ) - 12) + 1 / ((B : ℝ) - 12) :=
            add_le_add (treePmf_top_branch_le hB100 hb2 K₀ x₀ ΔK hΔK_ge1 d₀)
              (treePmf_top_branch_le hB100 hb2 K₀ x₀ ΔK hΔK_ge1 (d₀ + 1))
        _ = 2 / ((B : ℝ) - 12) := by ring
    have hB7 : (10 ^ 7 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hlt_frac : 2 / ((B : ℝ) - 12) < 24 / 25 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  obtain ⟨m₁, hm₁_mem, hm₁_sep⟩ := hex_m₁
  refine ⟨m₀, m₁,
    Finset.mem_range.mp (by simp only [GoodM, Finset.mem_filter] at hm₀_mem; exact hm₀_mem.1),
    Finset.mem_range.mp (by simp only [GoodM, Finset.mem_filter] at hm₁_mem; exact hm₁_mem.1),
    hm₁_sep,
    by simp only [GoodM, Finset.mem_filter] at hm₀_mem; exact hm₀_mem.2.1,
    by simp only [GoodM, Finset.mem_filter] at hm₁_mem; exact hm₁_mem.2.1, ?_⟩
  intro m hm x hx r hr t ht
  have hm_good : m ∈ GoodM := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hmain : ‖S_sum r t m‖ / (L'_fn r : ℝ) < ε / 2 := by
    simp only [GoodM, Finset.mem_filter] at hm_good
    exact hm_good.2.2 r hr t ht
  have hdist : |x - x_pt m| ≤ 1 / (B : ℝ) ^ (K₀ + ΔK) := by
    rw [abs_le]; dsimp [x_pt]
    have h1 : x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + ΔK) ≤ x := hx.1
    have h2 : x ≤ x₀ + ((m : ℝ) + 1) / (B : ℝ) ^ (K₀ + ΔK) := hx.2
    have hdiff : (x₀ + ((m : ℝ) + 1) / (B : ℝ) ^ (K₀ + ΔK)) - (x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + ΔK)) =
        1 / (B : ℝ) ^ (K₀ + ΔK) := by ring
    exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) ^ (K₀ + ΔK) by positivity], by linarith⟩
  have hL''_ge := hL''_large r hr
  have hL'_ge : 2 * D_top + 1 ≤ L'_fn r := by dsimp only [L''_fn] at hL''_ge; omega
  have hD_pert_t : 2 * Real.pi * (t : ℝ) / (2 : ℝ) ^ D_top ≤ ε / 4 := by
    have ht_le : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
    calc 2 * Real.pi * (t : ℝ) / (2 : ℝ) ^ D_top
        ≤ 2 * Real.pi * (T_max : ℝ) / (2 : ℝ) ^ D_top := by gcongr
      _ ≤ ε / 4 := hD_pert
  have hD_tail : (D_top : ℝ) / (L'_fn r : ℝ) ≤ ε / 4 := by
    have hL'_gt : 4 * (D_top : ℝ) / ε < (L'_fn r : ℝ) := by
      have h1 : 4 * (D_top : ℝ) / ε < (L_min_raw : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL_min_raw
      have h2 : (L_min_raw : ℝ) ≤ (L'_fn r : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left L_min_raw _) hL''_ge) (Nat.sub_le (L'_fn r) D_top)
      exact lt_of_lt_of_le h1 h2
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L'_fn r) : (0 : ℝ) < (L'_fn r : ℝ))]
    have := (div_lt_iff₀ hε0).mp hL'_gt; linarith
  exact weyl_interval_perturbation hB2 (hR_ge2 r hr) hdist hL'_ge hD_pert_t hD_tail hmain

/-! ### 5. Unpruned Base-4 Finite-Stage Selection (for `S = ∅`) -/

/-- For `S = ∅`, an unpruned base-4 uniform discrete measure gives two disjoint closed subintervals
with `< ε` Weyl averages for all `r ∈ R_fin`, `t ∈ [1, T_max]`, for ANY `K₀ ≥ 1` and `ΔK ≥ Δ_min`! -/
theorem finite_stage_unpruned {R_fin : Finset ℕ} (hR_ne : R_fin.Nonempty) (hR_ge2 : ∀ r ∈ R_fin, 2 ≤ r)
    {T_max : ℕ} (hT_max : 1 ≤ T_max) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Δ_min : ℕ, 1 ≤ Δ_min ∧
      ∀ (K₀ ΔK : ℕ) (a₀ : ℤ),
        Δ_min ≤ ΔK →
        ∃ m₀ m₁ : ℕ, m₀ < 4 ^ ΔK ∧ m₁ < 4 ^ ΔK ∧
          m₀ / 4 ^ (ΔK - 1) + 2 ≤ m₁ / 4 ^ (ΔK - 1) ∧
          ∀ m ∈ ({m₀, m₁} : Finset ℕ),
            ∀ x ∈ Set.Icc ((a₀ : ℝ) / (4 : ℝ) ^ K₀ + (m : ℝ) / (4 : ℝ) ^ (K₀ + ΔK))
                          ((a₀ : ℝ) / (4 : ℝ) ^ K₀ + ((m : ℝ) + 1) / (4 : ℝ) ^ (K₀ + ΔK)),
              ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max,
                ‖(∑ n ∈ Finset.Ico ⌈(K₀ : ℝ) * Real.logb (r : ℝ) 4⌉₊
                    ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊,
                  e ((t : ℝ) * (r : ℝ) ^ n * x)) /
                  (((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊ -
                    ⌈(K₀ : ℝ) * Real.logb (r : ℝ) 4⌉₊ : ℕ) : ℝ) : ℂ)‖ < ε := by
  classical
  let C_rt : ℝ := (R_fin.card : ℝ) * (T_max : ℝ)
  have hCrt_pos : 0 < C_rt := mul_pos (by exact_mod_cast hR_ne.card_pos) (by positivity)
  let δ : ℝ := ε ^ 2 / (100 * C_rt)
  have hδ0 : 0 < δ := by positivity
  have hD_ex : ∃ D_top : ℕ, 2 * T_max ≤ 2 ^ D_top ∧
      2 * Real.pi * (T_max : ℝ) / (2 : ℝ) ^ D_top ≤ ε / 4 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * Real.pi * (T_max : ℝ) / ε)
    refine ⟨max N (2 * T_max), le_trans (le_max_right _ _) Nat.lt_two_pow_self.le, ?_⟩
    have hpow_ge : (max N (2 * T_max) : ℝ) ≤ (2 : ℝ) ^ (max N (2 * T_max)) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    have hgt : 8 * Real.pi * (T_max : ℝ) / ε < (2 : ℝ) ^ (max N (2 * T_max)) :=
      lt_of_lt_of_le (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N (2 * T_max))) hpow_ge
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)]
    have h1 := (div_lt_iff₀ hε0).mp hgt; linarith
  obtain ⟨D_top, hD_top, hD_pert⟩ := hD_ex
  let c_log : ℝ := R_fin.inf' hR_ne (fun r => Real.logb (r : ℝ) 4)
  have hc_log_pos : 0 < c_log := by
    rw [Finset.lt_inf'_iff]; intro r hr
    exact Real.logb_pos (by exact_mod_cast (by have := hR_ge2 r hr; omega : 1 < r)) (by norm_num)
  obtain ⟨L_min_raw, hL_min_raw⟩ := exists_nat_gt (max (5 / δ) (4 * (D_top : ℝ) / ε))
  let L_min : ℕ := max L_min_raw (2 * D_top + 10)
  obtain ⟨Δ_raw, hΔ_raw⟩ := exists_nat_gt (((L_min + D_top + 2 : ℕ) : ℝ) / c_log)
  let Δ_min : ℕ := max Δ_raw 1
  refine ⟨Δ_min, le_max_right _ _, ?_⟩
  intro K₀ ΔK a₀ hΔK
  have hΔK1 : 1 ≤ ΔK := le_trans (le_max_right _ _) hΔK
  set x₀ : ℝ := (a₀ : ℝ) / (4 : ℝ) ^ K₀
  let x_pt : ℕ → ℝ := fun m => x₀ + (m : ℝ) / (4 : ℝ) ^ (K₀ + ΔK)
  let w : ℕ → ℝ := fun _ => 1 / (4 : ℝ) ^ ΔK
  have hw_nn : ∀ m, 0 ≤ w m := fun _ => by dsimp [w]; positivity
  have hw_sum : ∑ m ∈ Finset.range (4 ^ ΔK), w m = 1 := by
    simp only [w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp [show (4 : ℝ) ^ ΔK ≠ 0 by positivity]
  let A_fn : ℕ → ℕ := fun r => ⌈(K₀ : ℝ) * Real.logb (r : ℝ) 4⌉₊
  let B_fn : ℕ → ℕ := fun r => ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊
  let L'_fn : ℕ → ℕ := fun r => B_fn r - A_fn r
  let L''_fn : ℕ → ℕ := fun r => L'_fn r - D_top
  let S_sum : ℕ → ℕ → ℕ → ℂ := fun r t m =>
    ∑ u ∈ Finset.range (L''_fn r), e ((t : ℝ) * (r : ℝ) ^ (A_fn r + u) * x_pt m)
  have hL''_large : ∀ r ∈ R_fin, L_min ≤ L''_fn r := by
    intro r hr
    have hlog_ge : c_log ≤ Real.logb (r : ℝ) 4 := Finset.inf'_le _ hr
    have hlog_pos : 0 < Real.logb (r : ℝ) 4 := lt_of_lt_of_le hc_log_pos hlog_ge
    have hΔgt : ((L_min + D_top + 2 : ℕ) : ℝ) / c_log < (ΔK : ℝ) :=
      lt_of_lt_of_le hΔ_raw (by exact_mod_cast le_trans (le_max_left Δ_raw 1) hΔK)
    have h1 : ((L_min + D_top + 2 : ℕ) : ℝ) < (ΔK : ℝ) * c_log := (div_lt_iff₀ hc_log_pos).mp hΔgt
    have h2 : (ΔK : ℝ) * c_log ≤ (ΔK : ℝ) * Real.logb (r : ℝ) 4 :=
      mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
    have hAB : A_fn r ≤ B_fn r := Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right K₀ ΔK) hlog_pos.le)
    have hB_ge : ((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) 4 ≤ (B_fn r : ℝ) := Nat.le_ceil _
    have hA_lt : (A_fn r : ℝ) < (K₀ : ℝ) * Real.logb (r : ℝ) 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub1 : (L'_fn r : ℝ) = (B_fn r : ℝ) - (A_fn r : ℝ) := Nat.cast_sub hAB
    have hL'_gt : ((L_min + D_top : ℕ) : ℝ) < (L'_fn r : ℝ) := by push_cast at hB_ge h1 ⊢; linarith
    have hL'_geN : L_min + D_top ≤ L'_fn r := by exact_mod_cast hL'_gt.le
    dsimp only [L''_fn]; omega
  have hL2_rt : ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max,
      ∑ m ∈ Finset.range (4 ^ ΔK), w m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 ≤ δ := by
    intro r hr t ht
    have hr2 : 2 ≤ r := hR_ge2 r hr
    have ht1 : 1 ≤ t ∧ t ≤ T_max := Finset.mem_Icc.mp ht
    have hL''_ge := hL''_large r hr
    have hL''_pos : (0 : ℝ) < (L''_fn r : ℝ) := by exact_mod_cast (by omega : 0 < L''_fn r)
    have hL'_ge_L'' : (L''_fn r : ℝ) ≤ (L'_fn r : ℝ) := by exact_mod_cast Nat.sub_le (L'_fn r) D_top
    have hL'_pos : (0 : ℝ) < (L'_fn r : ℝ) := lt_of_lt_of_le hL''_pos hL'_ge_L''
    have hexp := L2_expand_discrete hw_sum x_pt r t (A_fn r) (L''_fn r)
    -- Uniform characteristic function `Z_unif ζ = e(ζ x₀) * prodG 4 K₀ (K₀ + ΔK) ζ`!
    have hZ_norm : ∀ u₁ ∈ Finset.range (L''_fn r), ∀ u₂ ∈ Finset.range u₁,
        ‖∑ m ∈ Finset.range (4 ^ ΔK), (w m : ℂ) *
          e ((((t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ)) : ℤ) : ℝ) * x_pt m)‖ ≤
          (1 / 2 : ℝ) ^ u₁ := by
      intro u₁ hu₁ u₂ hu₂
      have hu₁' : u₁ < L''_fn r := Finset.mem_range.mp hu₁
      have hu₂' : u₂ < u₁ := Finset.mem_range.mp hu₂
      set ζ : ℤ := (t : ℤ) * ((r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ))
      have hfactor : ∑ m ∈ Finset.range (4 ^ ΔK), (w m : ℂ) * e ((ζ : ℝ) * x_pt m) =
          e ((ζ : ℝ) * x₀) * prodG 4 K₀ (K₀ + ΔK) ζ := by
        have hpg := prodG_eq_avg (B := 4) (by norm_num) ΔK K₀ ζ
        rw [hpg, Finset.mul_sum]
        have hrew : ∀ m ∈ Finset.range (4 ^ ΔK),
            (w m : ℂ) * e ((ζ : ℝ) * x_pt m) =
            e ((ζ : ℝ) * x₀) * ((((4 ^ ΔK : ℕ) : ℂ)⁻¹) * e ((m : ℝ) * (ζ : ℝ) / (4 : ℝ) ^ (K₀ + ΔK))) := by
          intro m _
          dsimp [w, x_pt]
          have h1 : (ζ : ℝ) * (x₀ + (m : ℝ) / (4 : ℝ) ^ (K₀ + ΔK)) =
              (ζ : ℝ) * x₀ + (m : ℝ) * (ζ : ℝ) / (4 : ℝ) ^ (K₀ + ΔK) := by ring
          rw [h1, e_add]; push_cast; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        congr 1
      rw [hfactor, norm_mul, norm_e, one_mul]
      have hζ_pos : 0 < ζ := by
        have hlt : r ^ (A_fn r + u₂) < r ^ (A_fn r + u₁) := Nat.pow_lt_pow_right (by omega) (by omega)
        have hltZ : ((r ^ (A_fn r + u₂) : ℕ) : ℤ) < ((r ^ (A_fn r + u₁) : ℕ) : ℤ) := by exact_mod_cast hlt
        have hsub : (0 : ℤ) < (r ^ (A_fn r + u₁) : ℤ) - (r ^ (A_fn r + u₂) : ℤ) := by push_cast at hltZ; omega
        exact mul_pos (by exact_mod_cast (by omega : 0 < t)) hsub
      have hζ_le : 2 * |ζ| ≤ (4 ^ (K₀ + ΔK) : ℤ) := by
        have hlt_Br : (A_fn r + u₁) + D_top < B_fn r := by
          dsimp only [L''_fn, L'_fn] at hu₁'
          omega
        have hrn := nat_pow_lt_div_of_lt_ceil_sub (B := 4) (by norm_num) hr2 (K₀ + ΔK) D_top (A_fn r + u₁) hlt_Br
        have h2ζ : 2 * |(ζ : ℝ)| ≤ (4 : ℝ) ^ (K₀ + ΔK) := by
          rw [abs_of_pos (by exact_mod_cast hζ_pos)]
          have hle1 : (ζ : ℝ) ≤ (t : ℝ) * (r : ℝ) ^ (A_fn r + u₁) := by
            dsimp [ζ]; push_cast; linarith [show (0 : ℝ) ≤ (t : ℝ) * (r : ℝ) ^ (A_fn r + u₂) by positivity]
          have h2t : 2 * (t : ℝ) ≤ (2 : ℝ) ^ D_top := by exact_mod_cast le_trans (Nat.mul_le_mul_left 2 ht1.2) hD_top
          calc 2 * (ζ : ℝ) ≤ (2 * (t : ℝ)) * (r : ℝ) ^ (A_fn r + u₁) := by linarith
            _ ≤ (2 : ℝ) ^ D_top * ((4 : ℝ) ^ (K₀ + ΔK) / (2 : ℝ) ^ D_top) :=
                mul_le_mul h2t hrn.le (by positivity) (by positivity)
            _ = (4 : ℝ) ^ (K₀ + ΔK) := by field_simp [show (2 : ℝ) ^ D_top ≠ 0 by positivity]
        exact_mod_cast h2ζ
      have hpg_bd := norm_prodG_le_div (B := 4) (by norm_num) (Nat.le_add_right K₀ ΔK) hζ_pos.ne' hζ_le
      have h2ζ_ge : (4 : ℝ) ^ K₀ * (2 : ℝ) ^ u₁ ≤ 2 * |(ζ : ℝ)| := by
        rw [abs_of_pos (by exact_mod_cast hζ_pos)]
        have h4K := nat_pow_le_of_ceil_logb (B := 4) (by norm_num) hr2 K₀
        have hr_u2 : 2 * (r : ℝ) ^ (A_fn r + u₂) ≤ (r : ℝ) ^ (A_fn r + u₁) := by
          have h1 : A_fn r + u₂ + 1 ≤ A_fn r + u₁ := by omega
          have h2 : (r : ℝ) ^ (A_fn r + u₂) * 2 ≤ (r : ℝ) ^ (A_fn r + u₂) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hr2) (by positivity)
          have h3 : (r : ℝ) ^ (A_fn r + u₂ + 1) ≤ (r : ℝ) ^ (A_fn r + u₁) :=
            pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) h1
          rw [pow_succ] at h3; linarith
        have h2u1 : (2 : ℝ) ^ u₁ ≤ (r : ℝ) ^ u₁ := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hr2) u₁
        have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1.1
        have hζ_ge : (r : ℝ) ^ (A_fn r + u₁) ≤ 2 * (ζ : ℝ) := by
          have hsub : (r : ℝ) ^ (A_fn r + u₁) ≤ 2 * ((r : ℝ) ^ (A_fn r + u₁) - (r : ℝ) ^ (A_fn r + u₂)) := by linarith
          have hsub_nn : 0 ≤ (r : ℝ) ^ (A_fn r + u₁) - (r : ℝ) ^ (A_fn r + u₂) := by linarith [show (0 : ℝ) ≤ (r : ℝ) ^ (A_fn r + u₁) by positivity]
          have hζR : (ζ : ℝ) = (t : ℝ) * ((r : ℝ) ^ (A_fn r + u₁) - (r : ℝ) ^ (A_fn r + u₂)) := by dsimp [ζ]; push_cast; ring
          rw [hζR]; nlinarith
        calc (4 : ℝ) ^ K₀ * (2 : ℝ) ^ u₁ ≤ (r : ℝ) ^ A_fn r * (r : ℝ) ^ u₁ :=
              mul_le_mul h4K h2u1 (by positivity) (by positivity)
          _ = (r : ℝ) ^ (A_fn r + u₁) := (pow_add _ _ _).symm
          _ ≤ 2 * (ζ : ℝ) := hζ_ge
      calc ‖prodG 4 K₀ (K₀ + ΔK) ζ‖ ≤ (4 : ℝ) ^ K₀ / (2 * |(ζ : ℝ)|) := hpg_bd
        _ ≤ (4 : ℝ) ^ K₀ / ((4 : ℝ) ^ K₀ * (2 : ℝ) ^ u₁) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2ζ_ge
        _ = (1 / 2 : ℝ) ^ u₁ := by
            rw [one_div_pow]; field_simp [show (4 : ℝ) ^ K₀ ≠ 0 by positivity, show (2 : ℝ) ^ u₁ ≠ 0 by positivity]
    have hsum_half : ∑ u₁ ∈ Finset.range (L''_fn r), (u₁ : ℝ) * (1 / 2 : ℝ) ^ u₁ ≤ 2 := by
      have haux : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (1 / 2 : ℝ) ^ k =
          2 - ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          push_cast; ring
      cases hL : L''_fn r with
      | zero => simp
      | succ n =>
        rw [haux n]
        linarith [show 0 ≤ ((n + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n by positivity]
    have htot : ∑ m ∈ Finset.range (4 ^ ΔK), w m * ‖S_sum r t m‖ ^ 2 ≤ (L''_fn r : ℝ) + 4 := by
      calc _ ≤ (L''_fn r : ℝ) + 2 * ∑ u₁ ∈ Finset.range (L''_fn r), ∑ u₂ ∈ Finset.range u₁, (1 / 2 : ℝ) ^ u₁ := by
            refine le_trans hexp (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
            exact Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => hZ_norm u₁ hu₁ u₂ hu₂
        _ = (L''_fn r : ℝ) + 2 * ∑ u₁ ∈ Finset.range (L''_fn r), (u₁ : ℝ) * (1 / 2 : ℝ) ^ u₁ := by
            congr 2; refine Finset.sum_congr rfl fun u₁ _ => by simp [nsmul_eq_mul]
        _ ≤ (L''_fn r : ℝ) + 4 := by linarith
    have h5_le : (L''_fn r : ℝ) + 4 ≤ δ * (L''_fn r : ℝ) ^ 2 := by
      have hL''_gt : 5 / δ < (L''_fn r : ℝ) := by
        have h1 : 5 / δ < (L_min_raw : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL_min_raw
        exact lt_of_lt_of_le h1 (by exact_mod_cast le_trans (le_max_left L_min_raw _) hL''_ge)
      have h1 : 5 < (L''_fn r : ℝ) * δ := (div_lt_iff₀ hδ0).mp hL''_gt
      have hL1 : (1 : ℝ) ≤ (L''_fn r : ℝ) := by exact_mod_cast (by omega : 1 ≤ L''_fn r)
      nlinarith
    have hdiv_eq : ∑ m ∈ Finset.range (4 ^ ΔK), w m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 =
        (∑ m ∈ Finset.range (4 ^ ΔK), w m * ‖S_sum r t m‖ ^ 2) / (L'_fn r : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => by rw [div_pow, mul_div_assoc]
    rw [hdiv_eq, div_le_iff₀ (pow_pos hL'_pos 2)]
    exact le_trans (le_trans htot h5_le) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL''_pos.le hL'_ge_L'' 2) hδ0.le)
  -- Markov + base-4 top-branch pigeonhole (2 branches ≤ 2/4 = 1/2 < 24/25)
  let GoodM := (Finset.range (4 ^ ΔK)).filter fun m =>
    ∀ r ∈ R_fin, ∀ t ∈ Finset.Icc 1 T_max, ‖S_sum r t m‖ / (L'_fn r : ℝ) < ε / 2
  let BadM := (Finset.range (4 ^ ΔK)).filter fun m =>
    ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)
  have hBadM_mass : ∑ m ∈ BadM, w m ≤ 1 / 25 := by
    have hsum_all : ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max,
        ∑ m ∈ Finset.range (4 ^ ΔK), w m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 ≤ ε ^ 2 / 100 := by
      calc _ ≤ ∑ _r ∈ R_fin, ∑ _t ∈ Finset.Icc 1 T_max, δ :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht => hL2_rt r hr t ht
        _ = C_rt * δ := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, C_rt]; ring
        _ = ε ^ 2 / 100 := by dsimp [δ]; field_simp [hCrt_pos.ne']
    have hmarkov : (ε / 2) ^ 2 * ∑ m ∈ BadM, w m ≤
        ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max,
          ∑ m ∈ Finset.range (4 ^ ΔK), w m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := by
      have hswap' : ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max,
          ∑ m ∈ Finset.range (4 ^ ΔK), w m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 =
          ∑ m ∈ Finset.range (4 ^ ΔK), w m *
            ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max, (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := by
        trans ∑ r ∈ R_fin, ∑ m ∈ Finset.range (4 ^ ΔK), ∑ t ∈ Finset.Icc 1 T_max,
            w m * (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      rw [hswap', Finset.mul_sum]
      calc ∑ m ∈ BadM, (ε / 2) ^ 2 * w m
          ≤ ∑ m ∈ BadM, w m * ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max, (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            simp only [BadM, Finset.mem_filter] at hm
            obtain ⟨r, hr, t, ht, hge⟩ := hm.2
            rw [mul_comm]
            apply mul_le_mul_of_nonneg_left _ (hw_nn m)
            have h1 : (ε / 2) ^ 2 ≤ (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
            have h2 : (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 ≤
                ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r t' m‖ / (L'_fn r : ℝ)) ^ 2 :=
              Finset.single_le_sum (f := fun t' => (‖S_sum r t' m‖ / (L'_fn r : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) ht
            have h3 : ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r t' m‖ / (L'_fn r : ℝ)) ^ 2 ≤
                ∑ r' ∈ R_fin, ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r' t' m‖ / (L'_fn r' : ℝ)) ^ 2 :=
              Finset.single_le_sum (f := fun r' => ∑ t' ∈ Finset.Icc 1 T_max, (‖S_sum r' t' m‖ / (L'_fn r' : ℝ)) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hr
            linarith
        _ ≤ ∑ m ∈ Finset.range (4 ^ ΔK), w m *
              ∑ r ∈ R_fin, ∑ t ∈ Finset.Icc 1 T_max, (‖S_sum r t m‖ / (L'_fn r : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by simp only [BadM, Finset.mem_filter] at hm; exact hm.1) (fun m _ _ =>
              mul_nonneg (hw_nn m) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcomb := le_trans hmarkov hsum_all
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    nlinarith
  have hGoodM_mass : 24 / 25 ≤ ∑ m ∈ GoodM, w m := by
    have hsplit : ∑ m ∈ Finset.range (4 ^ ΔK), w m = (∑ m ∈ BadM, w m) + (∑ m ∈ GoodM, w m) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (4 ^ ΔK))
        (fun m => ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)) w).symm
      have hBad_eq : BadM = (Finset.range (4 ^ ΔK)).filter (fun m => ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)) := by
        ext m; simp [BadM]
      have hGood_eq : GoodM = (Finset.range (4 ^ ΔK)).filter (fun m => ¬ ∃ r ∈ R_fin, ∃ t ∈ Finset.Icc 1 T_max, ε / 2 ≤ ‖S_sum r t m‖ / (L'_fn r : ℝ)) := by
        ext m; simp only [GoodM, Finset.mem_filter]; constructor
        · rintro ⟨hm1, h⟩; exact ⟨hm1, fun ⟨r, hr, t, ht, hge⟩ => not_lt_of_ge hge (h r hr t ht)⟩
        · rintro ⟨hm1, h⟩; refine ⟨hm1, fun r hr t ht => ?_⟩; by_contra hle; push Not at hle; exact h ⟨r, hr, t, ht, hle⟩
      rw [hBad_eq, hGood_eq]; exact h1
    rw [hw_sum] at hsplit; linarith
  have hGoodM_ne : GoodM.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hGoodM_mass; norm_num at hGoodM_mass
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image GoodM (fun m => m / 4 ^ (ΔK - 1)) hGoodM_ne
  set d₀ := m₀ / 4 ^ (ΔK - 1)
  have hbranch_le : ∀ d : ℕ, ∑ m ∈ (Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d), w m ≤ 1 / 4 := by
    intro d
    have hsub : (Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d) ⊆
        Finset.Ico (d * 4 ^ (ΔK - 1)) ((d + 1) * 4 ^ (ΔK - 1)) := by
      intro m hm
      have hd := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Ico]
      have hpos : 0 < 4 ^ (ΔK - 1) := by positivity
      have hmod := Nat.div_add_mod m (4 ^ (ΔK - 1))
      have hlt := Nat.mod_lt m hpos
      rw [hd, mul_comm] at hmod
      constructor <;> [omega; nlinarith]
    have hcard : ((Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d)).card ≤ 4 ^ (ΔK - 1) := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      have : (d + 1) * 4 ^ (ΔK - 1) - d * 4 ^ (ΔK - 1) = 4 ^ (ΔK - 1) := by
        rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      omega
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    have h4eq : (4 : ℝ) ^ ΔK = 4 * (4 : ℝ) ^ (ΔK - 1) := by
      conv_lhs => rw [show ΔK = (ΔK - 1) + 1 by omega, pow_succ]
      ring
    rw [h4eq]
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (ΔK - 1) := by positivity
    calc (((Finset.range (4 ^ ΔK)).filter _).card : ℝ) * (1 / (4 * (4 : ℝ) ^ (ΔK - 1)))
        ≤ (4 : ℝ) ^ (ΔK - 1) * (1 / (4 * (4 : ℝ) ^ (ΔK - 1))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / 4 := by field_simp [hpos.ne']
  have hex_m₁ : ∃ m₁ ∈ GoodM, d₀ + 2 ≤ m₁ / 4 ^ (ΔK - 1) := by
    by_contra hnone; push Not at hnone
    have hsub : GoodM ⊆ ((Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d₀)) ∪
        ((Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d₀ + 1)) := by
      intro m hm
      have hge := hm₀_min m hm
      have hlt := hnone m hm
      have hm_rng : m ∈ Finset.range (4 ^ ΔK) := by simp only [GoodM, Finset.mem_filter] at hm; exact hm.1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases heq : m / 4 ^ (ΔK - 1) = d₀
      · exact Or.inl ⟨hm_rng, heq⟩
      · exact Or.inr ⟨hm_rng, by omega⟩
    have hmass_le : ∑ m ∈ GoodM, w m ≤ 1 / 2 := by
      calc ∑ m ∈ GoodM, w m
          ≤ ∑ m ∈ ((Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d₀)) ∪
              ((Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d₀ + 1)), w m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nn m)
        _ ≤ (∑ m ∈ (Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d₀), w m) +
            (∑ m ∈ (Finset.range (4 ^ ΔK)).filter (fun m => m / 4 ^ (ΔK - 1) = d₀ + 1), w m) :=
            finset_sum_union_le (fun m _ => hw_nn m)
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hbranch_le d₀) (hbranch_le (d₀ + 1))
        _ = 1 / 2 := by norm_num
    linarith
  obtain ⟨m₁, hm₁_mem, hm₁_sep⟩ := hex_m₁
  refine ⟨m₀, m₁,
    Finset.mem_range.mp (by simp only [GoodM, Finset.mem_filter] at hm₀_mem; exact hm₀_mem.1),
    Finset.mem_range.mp (by simp only [GoodM, Finset.mem_filter] at hm₁_mem; exact hm₁_mem.1),
    hm₁_sep, ?_⟩
  intro m hm x hx r hr t ht
  have hm_good : m ∈ GoodM := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> assumption
  have hmain : ‖S_sum r t m‖ / (L'_fn r : ℝ) < ε / 2 := by
    simp only [GoodM, Finset.mem_filter] at hm_good
    exact hm_good.2 r hr t ht
  have hdist : |x - x_pt m| ≤ 1 / (4 : ℝ) ^ (K₀ + ΔK) := by
    rw [abs_le]; dsimp [x_pt]
    have h1 : x₀ + (m : ℝ) / (4 : ℝ) ^ (K₀ + ΔK) ≤ x := hx.1
    have h2 : x ≤ x₀ + ((m : ℝ) + 1) / (4 : ℝ) ^ (K₀ + ΔK) := hx.2
    have hdiff : (x₀ + ((m : ℝ) + 1) / (4 : ℝ) ^ (K₀ + ΔK)) - (x₀ + (m : ℝ) / (4 : ℝ) ^ (K₀ + ΔK)) =
        1 / (4 : ℝ) ^ (K₀ + ΔK) := by ring
    exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (4 : ℝ) ^ (K₀ + ΔK) by positivity], by linarith⟩
  have hL''_ge := hL''_large r hr
  have hL'_ge : 2 * D_top + 1 ≤ L'_fn r := by dsimp only [L''_fn] at hL''_ge; omega
  have hD_pert_t : 2 * Real.pi * (t : ℝ) / (2 : ℝ) ^ D_top ≤ ε / 4 := by
    have ht_le : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
    calc 2 * Real.pi * (t : ℝ) / (2 : ℝ) ^ D_top
        ≤ 2 * Real.pi * (T_max : ℝ) / (2 : ℝ) ^ D_top := by gcongr
      _ ≤ ε / 4 := hD_pert
  have hD_tail : (D_top : ℝ) / (L'_fn r : ℝ) ≤ ε / 4 := by
    have hL'_gt : 4 * (D_top : ℝ) / ε < (L'_fn r : ℝ) := by
      have h1 : 4 * (D_top : ℝ) / ε < (L_min_raw : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL_min_raw
      have h2 : (L_min_raw : ℝ) ≤ (L'_fn r : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left L_min_raw _) hL''_ge) (Nat.sub_le (L'_fn r) D_top)
      exact lt_of_lt_of_le h1 h2
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L'_fn r) : (0 : ℝ) < (L'_fn r : ℝ))]
    have := (div_lt_iff₀ hε0).mp hL'_gt; linarith
  exact weyl_interval_perturbation (B := 4) (by norm_num) (hR_ge2 r hr) hdist hL'_ge hD_pert_t hD_tail hmain

end BecherBugeaud261209007
