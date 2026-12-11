module

public import BumpAndWiener
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace BecherBugeaud261209007

open Filter Topology
open scoped BigOperators

/-! ### 1. Scale parameters `Q_k`, `λ_k`, transition kernel `w_k`, and Lemma 2.2 -/

/-- `Q_k = max {bk^m | bk^m ≤ B^(k-1)} = bk ^ (Nat.log bk (B^(k-1)))`. -/
def Qscale (B bk k : ℕ) : ℕ :=
  bk ^ (Nat.log bk (B ^ (k - 1)))

/-- Normalized scale `λ_k = Q_k / B^(k-1) ∈ (1/bk, 1]`. -/
noncomputable def lamScale (B bk k : ℕ) : ℝ :=
  (Qscale B bk k : ℝ) / (B : ℝ) ^ (k - 1)

lemma Qscale_le (B bk k : ℕ) (hB : 1 ≤ B) : Qscale B bk k ≤ B ^ (k - 1) := by
  unfold Qscale
  exact Nat.pow_log_le_self bk (by positivity : B ^ (k - 1) ≠ 0)

lemma Qscale_pos (B bk k : ℕ) (hbk : 1 ≤ bk) : 1 ≤ Qscale B bk k := by
  unfold Qscale
  exact Nat.one_le_pow _ _ (by omega)

lemma lt_mul_Qscale {B bk : ℕ} (hB : 1 ≤ B) (hbk : 2 ≤ bk) (k : ℕ) :
    B ^ (k - 1) < bk * Qscale B bk k := by
  unfold Qscale
  have := Nat.lt_pow_succ_log_self (by omega : 1 < bk) (B ^ (k - 1))
  simpa [pow_succ'] using this

lemma lamScale_bounds {B bk : ℕ} (hB : 1 ≤ B) (hbk : 2 ≤ bk) (k : ℕ) :
    1 / (bk : ℝ) < lamScale B bk k ∧ lamScale B bk k ≤ 1 := by
  unfold lamScale
  have hBk_pos : (0 : ℝ) < (B : ℝ) ^ (k - 1) := by positivity
  have hbk_pos : (0 : ℝ) < (bk : ℝ) := by positivity
  constructor
  · rw [div_lt_div_iff₀ hbk_pos hBk_pos, one_mul]
    have := lt_mul_Qscale hB hbk k
    rw [mul_comm] at this
    exact_mod_cast this
  · rw [div_le_one hBk_pos]
    exact_mod_cast Qscale_le B bk k hB

lemma lamScale_pos {B bk : ℕ} (hB : 1 ≤ B) (hbk : 2 ≤ bk) (k : ℕ) :
    0 < lamScale B bk k := by
  have hbk_pos : (0 : ℝ) < (bk : ℝ) := by exact_mod_cast (by omega : 0 < bk)
  exact lt_trans (by positivity) (lamScale_bounds hB hbk k).1

lemma Qscale_one (B bk : ℕ) : Qscale B bk 1 = 1 := by
  simp [Qscale]

/-- Unnormalized transition weight `1 - h_λ(u + λ (d + 1/2) / B)`. -/
noncomputable def rawW (B : ℕ) (lam u : ℝ) (d : ℕ) : ℝ :=
  1 - hBump B lam (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ))

/-- Normalizing denominator `∑_{d < B} rawW B lam u d`. -/
noncomputable def denomW (B : ℕ) (lam u : ℝ) : ℝ :=
  ∑ d ∈ Finset.range B, rawW B lam u d

/-- Normalized child transition probability `w(d | u)`. -/
noncomputable def transW (B : ℕ) (lam u : ℝ) (d : ℕ) : ℝ :=
  rawW B lam u d / denomW B lam u

lemma denomW_ge {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (u : ℝ) :
    (B : ℝ) - 12 ≤ denomW B lam u := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  let t : ℕ → ℝ := fun d => u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ)
  let Bad := (Finset.range B).filter (fun d => distT (t d) < 3 * lam / (B : ℝ))
  -- Every `d ∈ Bad` has nearest integer in `{k₀, k₀ + 1}` where `k₀ = ⌊u + 1/2⌋`
  let k₀ : ℤ := ⌊u + 1 / 2⌋
  let Bad0 := Bad.filter (fun d => |t d - (k₀ : ℝ)| < 3 * lam / (B : ℝ))
  let Bad1 := Bad.filter (fun d => |t d - ((k₀ + 1 : ℤ) : ℝ)| < 3 * lam / (B : ℝ))
  have hBad_sub : Bad ⊆ Bad0 ∪ Bad1 := by
    intro d hd
    have hdm := Finset.mem_filter.mp hd
    have hdB : d < B := Finset.mem_range.mp hdm.1
    obtain ⟨k, hk⟩ := exists_int_distT (t d)
    have htk_lt : |t d - (k : ℝ)| < 3 * lam / (B : ℝ) := hk.symm ▸ hdm.2
    have h3 : 3 * lam / (B : ℝ) < 1 / 4 := by
      have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      rw [div_lt_div_iff₀ hB_pos (by norm_num)]; nlinarith
    have htd_lo : u < t d := by dsimp [t]; linarith [show 0 < lam * ((d : ℝ) + 1 / 2) / (B : ℝ) by positivity]
    have htd_hi : t d < u + 1 := by
      dsimp [t]
      have hd1 : (d : ℝ) + 1 / 2 < (B : ℝ) := by
        have : (d : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hdB
        linarith
      have hdiv : lam * ((d : ℝ) + 1 / 2) / (B : ℝ) < 1 := by
        rw [div_lt_one hB_pos]; nlinarith
      linarith
    have hk₀_le : (k₀ : ℝ) ≤ u + 1 / 2 := Int.floor_le _
    have hk₀_gt : u + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hk_bounds : (k₀ : ℝ) - 1 < (k : ℝ) ∧ (k : ℝ) < (k₀ : ℝ) + 2 := by
      have habs := abs_lt.mp (lt_trans htk_lt h3)
      constructor <;> linarith
    have hk_int : k = k₀ ∨ k = k₀ + 1 := by
      have h1 : k₀ - 1 < k := by exact_mod_cast hk_bounds.1
      have h2 : k < k₀ + 2 := by exact_mod_cast hk_bounds.2
      omega
    rw [Finset.mem_union]
    rcases hk_int with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨hd, htk_lt⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hd, htk_lt⟩)
  have hcard_six : ∀ c : ℝ, (Bad.filter (fun d => |t d - c| < 3 * lam / (B : ℝ))).card ≤ 6 := by
    intro c
    set S := Bad.filter (fun d => |t d - c| < 3 * lam / (B : ℝ))
    by_cases hemp : S.Nonempty
    · obtain ⟨d_min, hmin_mem, hmin_le⟩ := Finset.exists_min_image S id hemp
      obtain ⟨d_max, hmax_mem, hmax_ge⟩ := Finset.exists_max_image S id hemp
      have hdiff_lt : d_max - d_min < 6 := by
        have h1 := abs_lt.mp (Finset.mem_filter.mp hmin_mem).2
        have h2 := abs_lt.mp (Finset.mem_filter.mp hmax_mem).2
        have htd : t d_max - t d_min < 6 * lam / (B : ℝ) := by
          linarith [show 3 * lam / (B : ℝ) + 3 * lam / (B : ℝ) = 6 * lam / (B : ℝ) by ring]
        have htd_eq : t d_max - t d_min = ((d_max : ℝ) - (d_min : ℝ)) * (lam / (B : ℝ)) := by
          dsimp [t]; ring
        rw [htd_eq] at htd
        have h6 : (d_max : ℝ) - (d_min : ℝ) < 6 := by
          exact lt_of_mul_lt_mul_right
            (by linarith [show 6 * (lam / (B : ℝ)) = 6 * lam / (B : ℝ) by ring])
            (by positivity : (0 : ℝ) ≤ lam / (B : ℝ))
        have hle : d_min ≤ d_max := hmin_le d_max hmax_mem
        have : ((d_max - d_min : ℕ) : ℝ) < 6 := by rw [Nat.cast_sub hle]; exact h6
        exact_mod_cast this
      have hsub_icc : S ⊆ Finset.Icc d_min d_max := fun d hd =>
        Finset.mem_Icc.mpr ⟨hmin_le d hd, hmax_ge d hd⟩
      have hle_card := Finset.card_le_card hsub_icc
      rw [Nat.card_Icc] at hle_card
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
  have hBad_card : Bad.card ≤ 12 :=
    le_trans (Finset.card_le_card hBad_sub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hcard_six _) (hcard_six _)))
  have hraw_nn : ∀ d ∈ Finset.range B, 0 ≤ rawW B lam u d := fun d _ => by
    unfold rawW; linarith [(hBump_bounds hB hlam0 (t d)).2]
  have hgood_one : ∀ d ∈ Finset.range B \ Bad, rawW B lam u d = 1 := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    have hge : 3 * lam / (B : ℝ) ≤ distT (t d) := by
      by_contra hlt; exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, not_le.mp hlt⟩)
    unfold rawW; rw [hBump_eq_zero hB hlam0 hge]; ring
  unfold denomW
  calc (B : ℝ) - 12 ≤ ((B - Bad.card : ℕ) : ℝ) := by
        have : Bad.card ≤ B := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        rw [Nat.cast_sub this]
        have : (Bad.card : ℝ) ≤ 12 := by exact_mod_cast hBad_card
        linarith
    _ = ((Finset.range B \ Bad).card : ℝ) := by
        have hsub : Bad ⊆ Finset.range B := Finset.filter_subset _ _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_range]
    _ = ∑ _d ∈ Finset.range B \ Bad, (1 : ℝ) := by simp
    _ = ∑ d ∈ Finset.range B \ Bad, rawW B lam u d :=
        Finset.sum_congr rfl fun d hd => (hgood_one d hd).symm
    _ ≤ ∑ d ∈ Finset.range B, rawW B lam u d :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun d hd _ => hraw_nn d hd)

lemma transW_nonneg {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (u : ℝ) (d : ℕ) : 0 ≤ transW B lam u d := by
  unfold transW rawW
  have h1 : 0 ≤ 1 - hBump B lam (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ)) := by
    linarith [(hBump_bounds hB hlam0 (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ))).2]
  have h2 : 0 < denomW B lam u := by
    have := denomW_ge hB hlam0 hlam1 u
    have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  exact div_nonneg h1 h2.le

lemma transW_le {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (u : ℝ) (d : ℕ) : transW B lam u d ≤ 1 / ((B : ℝ) - 12) := by
  unfold transW rawW
  have h1 : 1 - hBump B lam (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ)) ≤ 1 := by
    linarith [(hBump_bounds hB hlam0 (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ))).1]
  have h2 := denomW_ge hB hlam0 hlam1 u
  have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  exact div_le_div₀ (by norm_num) h1 (by linarith) h2

lemma transW_sum_one {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (u : ℝ) : ∑ d ∈ Finset.range B, transW B lam u d = 1 := by
  unfold transW
  rw [← Finset.sum_div]
  have hpos : 0 < denomW B lam u := by
    have := denomW_ge hB hlam0 hlam1 u
    have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  exact div_self hpos.ne'

/-- Exact identity relating `transW` characteristic sum to `gDir + Psi_fn`. -/
lemma transW_fourier_step {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (u θ : ℝ) :
    ∑ d ∈ Finset.range B, (transW B lam u d : ℂ) * e ((d : ℝ) * θ) =
      gDir B θ + Psi_fn B lam u θ := by
  have hB_ne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_pos : 0 < denomW B lam u := by
    have := denomW_ge hB hlam0 hlam1 u
    have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hden_eq : (denomW B lam u : ℂ) = (B : ℂ) * (1 - H_fn B lam u) := by
    unfold denomW rawW H_fn F_fn
    simp only [Complex.ofReal_sum, Complex.ofReal_sub, mul_zero, e_zero,
      mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Complex.ofReal_natCast, Complex.ofReal_one]
    rw [mul_sub, mul_one, mul_inv_cancel_left₀ hB_ne]
  have h1H_ne : 1 - H_fn B lam u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_eq
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne' hden_eq
  unfold transW
  simp_rw [Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div]
  have hnum_eq : ∑ d ∈ Finset.range B, (rawW B lam u d : ℂ) * e ((d : ℝ) * θ) =
      (B : ℂ) * (gDir B θ - F_fn B lam u θ) := by
    unfold rawW gDir F_fn
    simp_rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [mul_sub, mul_inv_cancel_left₀ hB_ne, mul_inv_cancel_left₀ hB_ne]
  rw [hnum_eq, hden_eq]
  unfold Psi_fn N_fn
  field_simp [hB_ne, h1H_ne]
  ring

/-- Lemma 2.2 (Closed-interval survival): if `transW B lamScale (Q_k x_prev) d > 0`, then every
`x ∈ [x_prev + d / B^k, x_prev + (d + 1) / B^k]` satisfies `3 Q_k / (2 B^k) ≤ distT (Q_k * x)`. -/
lemma closed_interval_survival {B bk k : ℕ} (hB : 100 ≤ B) (hbk : 2 ≤ bk) (hk : 1 ≤ k)
    {x_prev : ℝ} {d : ℕ}
    (hpos : 0 < transW B (lamScale B bk k) ((Qscale B bk k : ℝ) * x_prev) d)
    {x : ℝ} (hx_lo : x_prev + (d : ℝ) / (B : ℝ) ^ k ≤ x)
    (hx_hi : x ≤ x_prev + ((d : ℝ) + 1) / (B : ℝ) ^ k) :
    3 * (Qscale B bk k : ℝ) / (2 * (B : ℝ) ^ k) ≤ distT ((Qscale B bk k : ℝ) * x) := by
  have hlam := lamScale_bounds (by omega : 1 ≤ B) hbk k
  have hlam0 : 0 < lamScale B bk k := lamScale_pos (by omega : 1 ≤ B) hbk k
  have hden_pos : 0 < denomW B (lamScale B bk k) ((Qscale B bk k : ℝ) * x_prev) := by
    have := denomW_ge hB hlam0 hlam.2 ((Qscale B bk k : ℝ) * x_prev)
    have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith
  have hraw_pos : 0 < rawW B (lamScale B bk k) ((Qscale B bk k : ℝ) * x_prev) d :=
    (div_pos_iff_of_pos_right hden_pos).mp hpos
  have hlt1 : hBump B (lamScale B bk k)
      ((Qscale B bk k : ℝ) * x_prev + lamScale B bk k * ((d : ℝ) + 1 / 2) / (B : ℝ)) < 1 := by
    unfold rawW at hraw_pos; linarith
  have hdist_mid : 2 * lamScale B bk k / (B : ℝ) <
      distT ((Qscale B bk k : ℝ) * x_prev + lamScale B bk k * ((d : ℝ) + 1 / 2) / (B : ℝ)) := by
    by_contra hle
    push Not at hle
    linarith [hBump_eq_one hB hlam0 hle]
  have hBk_eq : (B : ℝ) ^ k = (B : ℝ) ^ (k - 1) * (B : ℝ) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hlamB : lamScale B bk k / (B : ℝ) = (Qscale B bk k : ℝ) / (B : ℝ) ^ k := by
    unfold lamScale; rw [hBk_eq]; ring
  set mid := x_prev + ((d : ℝ) + 1 / 2) / (B : ℝ) ^ k
  have hmid_eq : (Qscale B bk k : ℝ) * mid =
      (Qscale B bk k : ℝ) * x_prev + lamScale B bk k * ((d : ℝ) + 1 / 2) / (B : ℝ) := by
    dsimp [mid]
    unfold lamScale; rw [hBk_eq]; ring
  have hdiff : |(Qscale B bk k : ℝ) * x - (Qscale B bk k : ℝ) * mid| ≤
      lamScale B bk k / (2 * (B : ℝ)) := by
    have h1 : |x - mid| ≤ 1 / (2 * (B : ℝ) ^ k) := by
      dsimp [mid]
      rw [abs_le]
      have hBk_pos : (0 : ℝ) < (B : ℝ) ^ k := by positivity
      have heq1 : (d : ℝ) / (B : ℝ) ^ k - ((d : ℝ) + 1 / 2) / (B : ℝ) ^ k = -(1 / (2 * (B : ℝ) ^ k)) := by ring
      have heq2 : ((d : ℝ) + 1) / (B : ℝ) ^ k - ((d : ℝ) + 1 / 2) / (B : ℝ) ^ k = 1 / (2 * (B : ℝ) ^ k) := by ring
      exact ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (Qscale B bk k : ℝ) * |x - mid|
        ≤ (Qscale B bk k : ℝ) * (1 / (2 * (B : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = lamScale B bk k / (2 * (B : ℝ)) := by unfold lamScale; rw [hBk_eq]; ring
  have htri : distT ((Qscale B bk k : ℝ) * mid) ≤
      distT ((Qscale B bk k : ℝ) * x) + distT ((Qscale B bk k : ℝ) * mid - (Qscale B bk k : ℝ) * x) := by
    have : (Qscale B bk k : ℝ) * mid = (Qscale B bk k : ℝ) * x +
        ((Qscale B bk k : ℝ) * mid - (Qscale B bk k : ℝ) * x) := by ring
    conv_lhs => rw [this]
    exact distT_add_le _ _
  have htri2 : distT ((Qscale B bk k : ℝ) * mid - (Qscale B bk k : ℝ) * x) ≤
      lamScale B bk k / (2 * (B : ℝ)) := by
    refine le_trans (distT_le_abs _) ?_
    rwa [abs_sub_comm]
  rw [hmid_eq] at htri htri2
  have hgoal : 3 * lamScale B bk k / (2 * (B : ℝ)) ≤ distT ((Qscale B bk k : ℝ) * x) := by
    linarith [show 2 * lamScale B bk k / (B : ℝ) - lamScale B bk k / (2 * (B : ℝ)) =
      3 * lamScale B bk k / (2 * (B : ℝ)) by ring]
  have hconv : 3 * (Qscale B bk k : ℝ) / (2 * (B : ℝ) ^ k) = 3 * lamScale B bk k / (2 * (B : ℝ)) := by
    unfold lamScale; rw [hBk_eq]; ring
  linarith

/-! ### 2. Recursive discrete tree measure `treePmf` and its properties -/

/-- Discrete probability mass function of `μ_{I, K₀ + s}` on `m ∈ {0, …, B^s - 1}`,
corresponding to left endpoint `x₀ + m / B^(K₀ + s)`. -/
noncomputable def treePmf (B : ℕ) (b : ℕ → ℕ) (K₀ : ℕ) (x₀ : ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | s + 1, m =>
      let k := K₀ + s + 1
      let x_prev := x₀ + ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s)
      treePmf B b K₀ x₀ s (m / B) *
        transW B (lamScale B (b k) k) ((Qscale B (b k) k : ℝ) * x_prev) (m % B)

lemma treePmf_nonneg {B : ℕ} (hB : 100 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (x₀ : ℝ) : ∀ s m : ℕ, 0 ≤ treePmf B b K₀ x₀ s m := by
  intro s
  induction s with
  | zero => intro m; unfold treePmf; split_ifs <;> norm_num
  | succ s ih =>
    intro m
    unfold treePmf
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb (K₀ + s + 1)) (K₀ + s + 1)
    exact mul_nonneg (ih (m / B))
      (transW_nonneg hB (lamScale_pos (by omega) (hb (K₀ + s + 1)) (K₀ + s + 1)) hlam.2 _ _)

/-- Helper to split a sum over `Finset.range (B ^ (s + 1))` into `q ∈ range (B^s)` and `d ∈ range B`. -/
lemma sum_range_pow_succ {α : Type*} [AddCommMonoid α] (B s : ℕ) (hB : 1 ≤ B) (f : ℕ → α) :
    ∑ m ∈ Finset.range (B ^ (s + 1)), f m =
      ∑ q ∈ Finset.range (B ^ s), ∑ d ∈ Finset.range B, f (q * B + d) := by
  rw [pow_succ, ← Finset.sum_product']
  refine Finset.sum_bij (fun m _ => (m / B, m % B)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt m (by omega)⟩
  · intro m₁ _ m₂ _ h
    have hq := congrArg Prod.fst h
    have hd := congrArg Prod.snd h
    have h1 := Nat.div_add_mod m₁ B
    have h2 := Nat.div_add_mod m₂ B
    dsimp at hq hd
    rw [hq, hd] at h1
    linarith
  · rintro ⟨q, d⟩ hqd
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hqd
    refine ⟨q * B + d, Finset.mem_range.mpr ?_, ?_⟩
    · have h1 : (q + 1) * B ≤ B ^ s * B := Nat.mul_le_mul_right B hqd.1
      rw [add_mul, one_mul] at h1; omega
    · ext
      · dsimp; rw [mul_comm q B, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hqd.2, add_zero]
      · dsimp; rw [mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt hqd.2]
  · intro m _
    congr 1
    have := Nat.div_add_mod m B
    linarith [Nat.mul_comm B (m / B)]

lemma treePmf_sum_one {B : ℕ} (hB : 100 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (x₀ : ℝ) : ∀ s : ℕ, ∑ m ∈ Finset.range (B ^ s), treePmf B b K₀ x₀ s m = 1 := by
  intro s
  induction s with
  | zero => simp [treePmf]
  | succ s ih =>
    rw [sum_range_pow_succ B s (by omega)]
    have hinner : ∀ q : ℕ, ∑ d ∈ Finset.range B, treePmf B b K₀ x₀ (s + 1) (q * B + d) =
        treePmf B b K₀ x₀ s q := by
      intro q
      have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb (K₀ + s + 1)) (K₀ + s + 1)
      have hstep : ∀ d ∈ Finset.range B,
          treePmf B b K₀ x₀ (s + 1) (q * B + d) =
            treePmf B b K₀ x₀ s q *
              transW B (lamScale B (b (K₀ + s + 1)) (K₀ + s + 1))
                ((Qscale B (b (K₀ + s + 1)) (K₀ + s + 1) : ℝ) *
                  (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) d := by
        intro d hd
        have hdB : d < B := Finset.mem_range.mp hd
        conv_lhs => unfold treePmf
        rw [show (q * B + d) / B = q by rw [mul_comm q B, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hdB, add_zero],
          show (q * B + d) % B = d by rw [mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt hdB]]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum,
        transW_sum_one hB (lamScale_pos (by omega) (hb (K₀ + s + 1)) (K₀ + s + 1)) hlam.2, mul_one]
    simp_rw [hinner]
    exact ih

/-- Total mass under any single depth-`(K₀ + 1)` branch `d₀ < B` is at most `1 / (B - 12)`. -/
lemma treePmf_top_branch_le {B : ℕ} (hB : 100 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (x₀ : ℝ) : ∀ s : ℕ, 1 ≤ s → ∀ d₀ : ℕ,
    ∑ m ∈ (Finset.range (B ^ s)).filter (fun m => m / B ^ (s - 1) = d₀),
      treePmf B b K₀ x₀ s m ≤ 1 / ((B : ℝ) - 12) := by
  intro s hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  induction t with
  | zero =>
    intro d₀
    simp only [Nat.succ_eq_add_one, zero_add, Nat.sub_self, pow_zero, Nat.div_one, pow_one]
    by_cases hd : d₀ < B
    · have hfilt : (Finset.range B).filter (fun m => m = d₀) = {d₀} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hd, h⟩⟩
      rw [hfilt, Finset.sum_singleton]
      unfold treePmf
      have hd0 : d₀ / B = 0 := Nat.div_eq_of_lt hd
      rw [hd0]
      simp only [treePmf, ↓reduceIte, one_mul]
      have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb (K₀ + 0 + 1)) (K₀ + 0 + 1)
      exact transW_le hB (lamScale_pos (by omega) (hb (K₀ + 0 + 1)) (K₀ + 0 + 1)) hlam.2 _ _
    · have hfilt : (Finset.range B).filter (fun m => m = d₀) = ∅ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        rintro ⟨hm, rfl⟩; exact hd hm
      rw [hfilt, Finset.sum_empty]
      have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      exact div_nonneg zero_le_one (by linarith)
  | succ t ih =>
    intro d₀
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb (K₀ + (t + 1) + 1)) (K₀ + (t + 1) + 1)
    -- Rewrite filter sum over `range (B ^ (t + 2))` using `sum_range_pow_succ`
    have hsum_eq : ∑ m ∈ (Finset.range (B ^ (t + 2))).filter (fun m => m / B ^ (t + 1) = d₀),
        treePmf B b K₀ x₀ (t + 2) m =
        ∑ q ∈ (Finset.range (B ^ (t + 1))).filter (fun q => q / B ^ t = d₀),
          treePmf B b K₀ x₀ (t + 1) q := by
      rw [Finset.sum_filter, sum_range_pow_succ B (t + 1) (by omega)]
      have hstep : ∀ q : ℕ,
          ∑ d ∈ Finset.range B, (if (q * B + d) / B ^ (t + 1) = d₀ then treePmf B b K₀ x₀ (t + 2) (q * B + d) else 0) =
          if q / B ^ t = d₀ then treePmf B b K₀ x₀ (t + 1) q else 0 := by
        intro q
        have hdiv : ∀ d ∈ Finset.range B, (q * B + d) / B ^ (t + 1) = q / B ^ t := by
          intro d hd
          have hdB : d < B := Finset.mem_range.mp hd
          rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm q B, Nat.mul_add_div (by omega : 0 < B),
            Nat.div_eq_of_lt hdB, add_zero]
        have hcongr : ∑ d ∈ Finset.range B,
            (if (q * B + d) / B ^ (t + 1) = d₀ then treePmf B b K₀ x₀ (t + 2) (q * B + d) else 0) =
            ∑ d ∈ Finset.range B,
            (if q / B ^ t = d₀ then treePmf B b K₀ x₀ (t + 1) q *
              transW B (lamScale B (b (K₀ + (t + 1) + 1)) (K₀ + (t + 1) + 1))
                ((Qscale B (b (K₀ + (t + 1) + 1)) (K₀ + (t + 1) + 1) : ℝ) *
                  (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + (t + 1)))) d else 0) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [hdiv d hd]
          have hdB : d < B := Finset.mem_range.mp hd
          split_ifs
          · conv_lhs => unfold treePmf
            rw [show (q * B + d) / B = q by rw [mul_comm q B, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hdB, add_zero],
              show (q * B + d) % B = d by rw [mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt hdB]]
          · rfl
        rw [hcongr]
        split_ifs
        · rw [← Finset.mul_sum, transW_sum_one hB (lamScale_pos (by omega) (hb (K₀ + (t + 1) + 1)) (K₀ + (t + 1) + 1)) hlam.2, mul_one]
        · simp
      rw [Finset.sum_congr rfl (fun q _ => hstep q), ← Finset.sum_filter]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ih ⊢
    rw [hsum_eq]
    exact ih (by omega) d₀

/-- If `treePmf B b K₀ x₀ s m > 0`, then every `x ∈ [x₀ + m / B^(K₀+s), x₀ + (m+1) / B^(K₀+s)]`
satisfies the survival gap at EVERY level `k ∈ {K₀ + 1, …, K₀ + s}`. -/
lemma treePmf_survival {B : ℕ} (hB : 100 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (x₀ : ℝ) : ∀ s m : ℕ, 0 < treePmf B b K₀ x₀ s m →
    ∀ k : ℕ, K₀ < k → k ≤ K₀ + s →
    ∀ x : ℝ, x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + s) ≤ x →
      x ≤ x₀ + ((m : ℝ) + 1) / (B : ℝ) ^ (K₀ + s) →
      3 * (Qscale B (b k) k : ℝ) / (2 * (B : ℝ) ^ k) ≤ distT ((Qscale B (b k) k : ℝ) * x) := by
  intro s
  induction s with
  | zero => intro m _ k hk1 hk2; omega
  | succ s ih =>
    intro m hpos k hk1 hk2 x hx_lo hx_hi
    unfold treePmf at hpos
    dsimp only at hpos
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb (K₀ + s + 1)) (K₀ + s + 1)
    have hp_prev_nn := treePmf_nonneg hB hb K₀ x₀ s (m / B)
    have hw_nn := transW_nonneg hB (lamScale_pos (by omega) (hb (K₀ + s + 1)) (K₀ + s + 1)) hlam.2
      ((Qscale B (b (K₀ + s + 1)) (K₀ + s + 1) : ℝ) * (x₀ + ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s))) (m % B)
    have hprev_pos : 0 < treePmf B b K₀ x₀ s (m / B) := by
      by_contra hle; have h0 : treePmf B b K₀ x₀ s (m / B) = 0 := le_antisymm (not_lt.mp hle) hp_prev_nn
      rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hw_pos : 0 < transW B (lamScale B (b (K₀ + s + 1)) (K₀ + s + 1))
        ((Qscale B (b (K₀ + s + 1)) (K₀ + s + 1) : ℝ) * (x₀ + ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s))) (m % B) := by
      by_contra hle
      have h0 : transW B (lamScale B (b (K₀ + s + 1)) (K₀ + s + 1)) _ (m % B) = 0 :=
        le_antisymm (not_lt.mp hle) hw_nn
      rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hm_split : (m : ℝ) = ((m / B : ℕ) : ℝ) * (B : ℝ) + ((m % B : ℕ) : ℝ) := by
      have := Nat.div_add_mod m B
      have h' : m = (m / B) * B + m % B := by linarith [Nat.mul_comm B (m / B)]
      exact_mod_cast h'
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hBk_pos : (0 : ℝ) < (B : ℝ) ^ (K₀ + s) := by positivity
    have hB_pow : (B : ℝ) ^ (K₀ + (s + 1)) = (B : ℝ) ^ (K₀ + s) * (B : ℝ) := by
      rw [← Nat.add_assoc, pow_succ]
    have hx_lo_split : x₀ + ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s) +
        ((m % B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s + 1) ≤ x := by
      have heq : (m : ℝ) / (B : ℝ) ^ (K₀ + (s + 1)) =
          ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s) + ((m % B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s + 1) := by
        rw [hm_split, ← Nat.add_assoc, pow_succ]; field_simp [hB_pos.ne', hBk_pos.ne']
      linarith
    have hx_hi_split : x ≤ x₀ + ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s) +
        (((m % B : ℕ) : ℝ) + 1) / (B : ℝ) ^ (K₀ + s + 1) := by
      have heq : ((m : ℝ) + 1) / (B : ℝ) ^ (K₀ + (s + 1)) =
          ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s) + (((m % B : ℕ) : ℝ) + 1) / (B : ℝ) ^ (K₀ + s + 1) := by
        rw [hm_split, ← Nat.add_assoc, pow_succ]; field_simp [hB_pos.ne', hBk_pos.ne']; ring
      linarith
    by_cases hkeq : k = K₀ + s + 1
    · subst hkeq
      exact closed_interval_survival hB (hb _) (by omega) hw_pos hx_lo_split hx_hi_split
    · have hk_le : k ≤ K₀ + s := by omega
      have hmod_le : ((m % B : ℕ) : ℝ) + 1 ≤ (B : ℝ) := by
        exact_mod_cast Nat.mod_lt m (by omega)
      have hx_lo_prev : x₀ + ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s) ≤ x := by
        linarith [div_nonneg (Nat.cast_nonneg (m % B)) (by positivity : (0 : ℝ) ≤ (B : ℝ) ^ (K₀ + s + 1))]
      have hx_hi_prev : x ≤ x₀ + (((m / B : ℕ) : ℝ) + 1) / (B : ℝ) ^ (K₀ + s) := by
        have h1 : (((m % B : ℕ) : ℝ) + 1) / (B : ℝ) ^ (K₀ + s + 1) ≤ 1 / (B : ℝ) ^ (K₀ + s) := by
          rw [pow_succ, div_le_div_iff₀ (by positivity) hBk_pos]; nlinarith
        have h2 : ((m / B : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + s) + 1 / (B : ℝ) ^ (K₀ + s) =
            (((m / B : ℕ) : ℝ) + 1) / (B : ℝ) ^ (K₀ + s) := by ring
        linarith
      exact ih (m / B) hprev_pos k hk1 hk_le x hx_lo_prev hx_hi_prev

/-! ### 3. Symmetric remainder `redMod`, characteristic function `Zchar`, and Lemma 3.2 -/

/-- Symmetric residue `redMod M z ∈ [-M/2, M/2]` congruent to `z` mod `M`. -/
def redMod (M : ℕ) (z : ℤ) : ℤ :=
  z - (M : ℤ) * ((z + (M : ℤ) / 2) / (M : ℤ))

lemma redMod_abs_le {M : ℕ} (hM : 1 ≤ M) (z : ℤ) :
    2 * |redMod M z| ≤ (M : ℤ) := by
  unfold redMod
  have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
  have hdiv := Int.mul_ediv_add_emod (z + (M : ℤ) / 2) (M : ℤ)
  have hmod_nn : 0 ≤ (z + (M : ℤ) / 2) % (M : ℤ) := Int.emod_nonneg _ hM_pos.ne'
  have hmod_lt : (z + (M : ℤ) / 2) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_pos
  have hdiff : z - (M : ℤ) * ((z + (M : ℤ) / 2) / (M : ℤ)) =
      (z + (M : ℤ) / 2) % (M : ℤ) - (M : ℤ) / 2 := by linarith
  rw [hdiff]
  rcases le_or_gt 0 ((z + (M : ℤ) / 2) % (M : ℤ) - (M : ℤ) / 2) with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg h]; omega

lemma redMod_eq_add_mul (M : ℕ) (z : ℤ) :
    ∃ q : ℤ, redMod M z = z + q * (M : ℤ) :=
  ⟨-((z + (M : ℤ) / 2) / (M : ℤ)), by unfold redMod; ring⟩

lemma e_redMod_mul {M : ℕ} (hM : 1 ≤ M) (z : ℤ) (a : ℤ) :
    e ((redMod M z : ℝ) * ((a : ℝ) / (M : ℝ))) = e ((z : ℝ) * ((a : ℝ) / (M : ℝ))) := by
  obtain ⟨q, hq⟩ := redMod_eq_add_mul M z
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have h1 : (redMod M z : ℝ) * ((a : ℝ) / (M : ℝ)) =
      (z : ℝ) * ((a : ℝ) / (M : ℝ)) + ((q * a : ℤ) : ℝ) := by
    rw [hq]; push_cast; field_simp [hM_ne]
  rw [h1, e_add_int]

/-- Characteristic function `Z_{K₀, K₀ + s}(ζ) = 𝔼_{μ_{I, K₀+s}}[e(ζ x)]`. -/
noncomputable def Zchar (B : ℕ) (b : ℕ → ℕ) (K₀ : ℕ) (x₀ : ℝ) (s : ℕ) (ζ : ℤ) : ℂ :=
  ∑ m ∈ Finset.range (B ^ s),
    (treePmf B b K₀ x₀ s m : ℂ) * e ((ζ : ℝ) * (x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + s)))

lemma norm_Zchar_le_one {B : ℕ} (hB : 100 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (x₀ : ℝ) (s : ℕ) (ζ : ℤ) : ‖Zchar B b K₀ x₀ s ζ‖ ≤ 1 := by
  unfold Zchar
  calc ‖∑ m ∈ Finset.range (B ^ s), (treePmf B b K₀ x₀ s m : ℂ) *
        e ((ζ : ℝ) * (x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + s)))‖
      ≤ ∑ m ∈ Finset.range (B ^ s), ‖(treePmf B b K₀ x₀ s m : ℂ) *
        e ((ζ : ℝ) * (x₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + s)))‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (B ^ s), treePmf B b K₀ x₀ s m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (treePmf_nonneg hB hb K₀ x₀ s m)]
    _ = 1 := treePmf_sum_one hB hb K₀ x₀ s

/-- Lemma 3.2(1): Exact step-down characteristic-function recurrence. -/
lemma Zchar_step_down {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (a₀ : ℤ) (s : ℕ) (ζ : ℤ) :
    let x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
    let k := K₀ + s + 1
    let lam := lamScale B (b k) k
    let Q := Qscale B (b k) k
    let θ := (ζ : ℝ) / (B : ℝ) ^ k
    Zchar B b K₀ x₀ (s + 1) ζ =
      gDir B θ * Zchar B b K₀ x₀ s ζ +
      ∑' ℓ : ℤ, Psi_hat B lam θ ℓ *
        Zchar B b K₀ x₀ s (redMod (B ^ (K₀ + s)) (ζ + ℓ * (Q : ℤ))) := by
  dsimp only
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  set k := K₀ + s + 1
  set lam := lamScale B (b k) k
  set Q := Qscale B (b k) k
  set θ := (ζ : ℝ) / (B : ℝ) ^ k
  have hB100 : 100 ≤ B := by omega
  have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb k) k
  have hlam0 : 0 < lam := lamScale_pos (by omega) (hb k) k
  have hPsi := psi_hat_master hB hlam0 hlam.2 θ
  unfold Zchar
  rw [sum_range_pow_succ B s (by omega)]
  -- Evaluate inner sum over `d ∈ Finset.range B`
  have hinner : ∀ q ∈ Finset.range (B ^ s),
      ∑ d ∈ Finset.range B, (treePmf B b K₀ x₀ (s + 1) (q * B + d) : ℂ) *
        e ((ζ : ℝ) * (x₀ + ((q * B + d : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + (s + 1)))) =
      (treePmf B b K₀ x₀ s q : ℂ) * e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
        (gDir B θ + Psi_fn B lam ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) θ) := by
    intro q _
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hBks_pos : (0 : ℝ) < (B : ℝ) ^ (K₀ + s) := by positivity
    have hterm : ∀ d ∈ Finset.range B,
        (treePmf B b K₀ x₀ (s + 1) (q * B + d) : ℂ) *
          e ((ζ : ℝ) * (x₀ + ((q * B + d : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + (s + 1)))) =
        ((treePmf B b K₀ x₀ s q : ℂ) * e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))) *
          ((transW B lam ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) d : ℂ) * e ((d : ℝ) * θ)) := by
      intro d hd
      have hdB : d < B := Finset.mem_range.mp hd
      have htree : treePmf B b K₀ x₀ (s + 1) (q * B + d) =
          treePmf B b K₀ x₀ s q * transW B lam ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) d := by
        conv_lhs => unfold treePmf
        rw [show (q * B + d) / B = q by rw [mul_comm q B, Nat.mul_add_div (by omega : 0 < B), Nat.div_eq_of_lt hdB, add_zero],
          show (q * B + d) % B = d by rw [mul_comm q B, Nat.mul_add_mod, Nat.mod_eq_of_lt hdB]]
      rw [htree, Complex.ofReal_mul]
      have hexp : (ζ : ℝ) * (x₀ + ((q * B + d : ℕ) : ℝ) / (B : ℝ) ^ (K₀ + (s + 1))) =
          (ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)) + (d : ℝ) * θ := by
        dsimp [θ, k]
        push_cast
        rw [← Nat.add_assoc, pow_succ]
        field_simp [hB_pos.ne', hBks_pos.ne']; ring
      rw [hexp, e_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      transW_fourier_step hB100 hlam0 hlam.2 _ θ]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_congr rfl (fun q _ => mul_add _ _ _), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  · -- Expand `Psi_fn = ∑' ℓ, Psi_hat ℓ * e(ℓ * Q * x_q)` and swap finite sum with `tsum`!
    have hsumm_q : ∀ q : ℕ, Summable (fun ℓ : ℤ =>
        (treePmf B b K₀ x₀ s q : ℂ) * e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
          (Psi_hat B lam θ ℓ * e ((ℓ : ℝ) * ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))))) := by
      intro q
      apply Summable.mul_left
      exact Summable.of_norm (by
        simpa [norm_mul, norm_e] using summable_norm_of_wSummable (by positivity) hPsi.1)
    have hrew : ∀ q ∈ Finset.range (B ^ s),
        (treePmf B b K₀ x₀ s q : ℂ) * e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
          Psi_fn B lam ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) θ =
        ∑' ℓ : ℤ, (treePmf B b K₀ x₀ s q : ℂ) * e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
          (Psi_hat B lam θ ℓ * e ((ℓ : ℝ) * ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))))) := by
      intro q _
      rw [← (hPsi.2.1 ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))).tsum_eq, tsum_mul_left]
    rw [Finset.sum_congr rfl hrew, ← Summable.tsum_finsetSum (fun q _ => hsumm_q q)]
    congr 1; funext ℓ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    -- Show `e(ζ * x_q) * e(ℓ * Q * x_q) = e(redMod (B^(K₀+s)) (ζ + ℓ * Q) * x_q)` since `x_q = int / B^(K₀+s)`!
    have hx_rat : x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s) =
        (((a₀ * (B : ℤ) ^ s + (q : ℤ) : ℤ) : ℝ) / ((B ^ (K₀ + s) : ℕ) : ℝ)) := by
      dsimp [x₀]
      have hB_pos : (0 : ℝ) < (B : ℝ) ^ K₀ := by positivity
      have hBs_pos : (0 : ℝ) < (B : ℝ) ^ s := by positivity
      push_cast; rw [pow_add]; field_simp [hB_pos.ne', hBs_pos.ne']
    have he_eq : e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
        e ((ℓ : ℝ) * ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))) =
        e ((redMod (B ^ (K₀ + s)) (ζ + ℓ * (Q : ℤ)) : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) := by
      rw [← e_add]
      have hsum_arg : (ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)) +
          (ℓ : ℝ) * ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) =
          (((ζ + ℓ * (Q : ℤ) : ℤ) : ℝ)) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)) := by
        push_cast; ring
      rw [hsum_arg, hx_rat]
      exact (e_redMod_mul (Nat.one_le_pow _ _ (by omega)) (ζ + ℓ * (Q : ℤ)) (a₀ * (B : ℤ) ^ s + q)).symm
    calc (treePmf B b K₀ x₀ s q : ℂ) * e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
          (Psi_hat B lam θ ℓ * e ((ℓ : ℝ) * ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))))
        = Psi_hat B lam θ ℓ * ((treePmf B b K₀ x₀ s q : ℂ) *
            (e ((ζ : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s))) *
              e ((ℓ : ℝ) * ((Q : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))))) := by ring
      _ = Psi_hat B lam θ ℓ * ((treePmf B b K₀ x₀ s q : ℂ) *
            e ((redMod (B ^ (K₀ + s)) (ζ + ℓ * (Q : ℤ)) : ℝ) * (x₀ + (q : ℝ) / (B : ℝ) ^ (K₀ + s)))) := by
          rw [he_eq]

/-- Telescoping product `∏_{i = a + 1}^m gDir B (ξ / B^i)`. -/
noncomputable def prodG (B a m : ℕ) (ξ : ℤ) : ℂ :=
  ∏ i ∈ Finset.Ioc a m, gDir B ((ξ : ℝ) / (B : ℝ) ^ i)

lemma prodG_self (B m : ℕ) (ξ : ℤ) : prodG B m m ξ = 1 := by
  simp [prodG]

lemma prodG_succ {B a m : ℕ} (ham : a ≤ m) (ξ : ℤ) :
    prodG B a (m + 1) ξ = gDir B ((ξ : ℝ) / (B : ℝ) ^ (m + 1)) * prodG B a m ξ := by
  unfold prodG
  rw [Finset.prod_Ioc_succ_top ham, mul_comm]

lemma norm_prodG_le_one {B : ℕ} (hB : 1 ≤ B) (a m : ℕ) (ξ : ℤ) : ‖prodG B a m ξ‖ ≤ 1 := by
  unfold prodG
  rw [norm_prod]
  refine (Finset.prod_induction (fun i => ‖gDir B ((ξ : ℝ) / (B : ℝ) ^ i)‖)
    (fun x => 0 ≤ x ∧ x ≤ 1)
    (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun i _ => ⟨norm_nonneg _, norm_gDir_le_one hB _⟩)).2

/-- Exact telescoping identity (Lemma 3.2(2)): `prodG B a m ξ = (1 / B^(m-a)) ∑_{n < B^(m-a)} e(n ξ / B^m)`. -/
lemma prodG_eq_avg {B : ℕ} (hB : 1 ≤ B) : ∀ (d a : ℕ) (ξ : ℤ),
    prodG B a (a + d) ξ =
      ((B ^ d : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (B ^ d), e ((n : ℝ) * (ξ : ℝ) / (B : ℝ) ^ (a + d)) := by
  intro d
  induction d with
  | zero => intro a ξ; simp [prodG, e_zero]
  | succ d ih =>
    intro a ξ
    rw [← Nat.add_assoc, prodG_succ (Nat.le_add_right a d), ih a ξ]
    rw [sum_range_pow_succ B d hB]
    unfold gDir
    have hpre : ((B : ℂ)⁻¹ * ∑ d_1 ∈ Finset.range B, e ((d_1 : ℝ) * ((ξ : ℝ) / (B : ℝ) ^ (a + d + 1)))) *
        (((B ^ d : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (B ^ d), e ((n : ℝ) * (ξ : ℝ) / (B : ℝ) ^ (a + d))) =
        ((B ^ (d + 1) : ℕ) : ℂ)⁻¹ *
          ((∑ d_1 ∈ Finset.range B, e ((d_1 : ℝ) * ((ξ : ℝ) / (B : ℝ) ^ (a + d + 1)))) *
           (∑ n ∈ Finset.range (B ^ d), e ((n : ℝ) * (ξ : ℝ) / (B : ℝ) ^ (a + d)))) := by
      rw [show ((B ^ (d + 1) : ℕ) : ℂ) = ((B ^ d : ℕ) : ℂ) * (B : ℂ) by push_cast; rw [pow_succ], mul_inv]
      ring
    rw [hpre]
    congr 1
    rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← e_add]
    congr 1
    have hB_ne : (B : ℝ) ≠ 0 := by positivity
    have hBad_ne : (B : ℝ) ^ (a + d) ≠ 0 := by positivity
    push_cast; rw [pow_succ]
    field_simp [hB_ne, hBad_ne]; ring

/-- Lemma 3.2(2) bound: `‖prodG B a m ξ‖ ≤ B^a / (2 |ξ|)` for `0 < |ξ| ≤ B^m / 2`. -/
lemma norm_prodG_le_div {B : ℕ} (hB : 2 ≤ B) {a m : ℕ} (ham : a ≤ m) {ξ : ℤ}
    (hξ0 : ξ ≠ 0) (hξ_le : 2 * |ξ| ≤ (B ^ m : ℤ)) :
    ‖prodG B a m ξ‖ ≤ (B : ℝ) ^ a / (2 * |(ξ : ℝ)|) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ham
  rw [prodG_eq_avg (by omega) d a ξ]
  set θ := (ξ : ℝ) / (B : ℝ) ^ (a + d)
  have hθ_abs : |θ| ≤ 1 / 2 := by
    dsimp [θ]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) ^ (a + d)),
      div_le_iff₀ (by positivity)]
    have : 2 * |(ξ : ℝ)| ≤ (B : ℝ) ^ (a + d) := by exact_mod_cast hξ_le
    linarith
  have hθ_pos : 0 < |θ| := by
    dsimp [θ]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) ^ (a + d))]
    exact div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hξ0)) (by positivity)
  have hdt : distT θ = |θ| := distT_eq_abs_of_abs_le_half hθ_abs
  have he_ne : e θ ≠ 1 := by
    intro h1; have := four_mul_distT_le_norm_e_sub_one θ
    rw [h1, sub_self, norm_zero, hdt] at this; linarith
  have havg_eq : ((B ^ d : ℕ) : ℂ)⁻¹ * ∑ n ∈ Finset.range (B ^ d), e ((n : ℝ) * (ξ : ℝ) / (B : ℝ) ^ (a + d)) =
      gDir (B ^ d) θ := by
    unfold gDir; congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    congr 1; dsimp [θ]; ring
  rw [havg_eq]
  have hmaj := norm_gDir_le_dirMaj (Nat.one_le_pow d B (by omega)) θ
  have hdm : dirMaj (B ^ d) θ ≤ 1 / (2 * ((B ^ d : ℕ) : ℝ) * distT θ) := by
    unfold dirMaj; rw [if_neg (hdt ▸ hθ_pos.ne')]; exact min_le_right _ _
  refine le_trans hmaj (le_trans hdm (le_of_eq ?_))
  rw [hdt, Nat.cast_pow]
  dsimp [θ]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) ^ (a + d)), pow_add]
  have hBa : (B : ℝ) ^ a ≠ 0 := by positivity
  have hBd : (B : ℝ) ^ d ≠ 0 := by positivity
  have hξR : |(ξ : ℝ)| ≠ 0 := (abs_pos.mpr (Int.cast_ne_zero.mpr hξ0)).ne'
  field_simp [hBa, hBd, hξR]

/-! ### 4. Unrolled Neumann operator `L_op`, splitting `L_good + L_bad`, and Good-Path Hitting Lemma -/

/-- Scale index `κ(B, ζ) = ⌈log_B(2 |ζ|)⌉ = Nat.clog B (2 * ζ.natAbs)`. -/
def kappaScale (B : ℕ) (ζ : ℤ) : ℕ :=
  Nat.clog B (2 * ζ.natAbs)

lemma kappaScale_bounds {B : ℕ} (hB : 2 ≤ B) {ζ : ℤ} (hζ : ζ ≠ 0) :
    (B : ℝ) ^ (kappaScale B ζ - 1) < 2 * |(ζ : ℝ)| ∧
      2 * |(ζ : ℝ)| ≤ (B : ℝ) ^ (kappaScale B ζ) := by
  unfold kappaScale
  have hpos : 1 < 2 * ζ.natAbs := by
    have : 1 ≤ ζ.natAbs := Int.natAbs_pos.mpr hζ; omega
  have hk_pos : 1 ≤ Nat.clog B (2 * ζ.natAbs) := by
    by_contra h0
    have heq : Nat.clog B (2 * ζ.natAbs) = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < B) (2 * ζ.natAbs)
    rw [heq, pow_zero] at hle; omega
  have hhi : 2 * ζ.natAbs ≤ B ^ Nat.clog B (2 * ζ.natAbs) :=
    Nat.le_pow_clog (by omega : 1 < B) (2 * ζ.natAbs)
  have hlo : B ^ (Nat.clog B (2 * ζ.natAbs) - 1) < 2 * ζ.natAbs := by
    have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < B) hpos
    exact h1
  have habs : |(ζ : ℝ)| = (ζ.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Domain predicate `D(K₀, K)`: `K₀ ≤ m ≤ K` and `2 * |ζ| ≤ B^m`. -/
def InDom (B K₀ K m : ℕ) (ζ : ℤ) : Prop :=
  K₀ ≤ m ∧ m ≤ K ∧ 2 * |ζ| ≤ (B ^ m : ℤ)

/-- Terminal term `T(m, ζ)` of the unrolled step-down identity. -/
noncomputable def Tterm (B K₀ : ℕ) (x₀ : ℝ) (m : ℕ) (ζ : ℤ) : ℂ :=
  if ζ = 0 then 1
  else if m ≤ K₀ then e ((ζ : ℝ) * x₀)
  else prodG B K₀ m ζ * e ((ζ : ℝ) * x₀)

lemma norm_Tterm_le_one {B : ℕ} (hB : 1 ≤ B) (K₀ : ℕ) (x₀ : ℝ) (m : ℕ) (ζ : ℤ) :
    ‖Tterm B K₀ x₀ m ζ‖ ≤ 1 := by
  unfold Tterm
  split_ifs
  · simp
  · rw [norm_e]
  · rw [norm_mul, norm_e, mul_one]; exact norm_prodG_le_one hB K₀ m ζ

lemma norm_Tterm_le_div {B : ℕ} (hB : 2 ≤ B) {K₀ m : ℕ} (x₀ : ℝ) (hm : K₀ ≤ m)
    {ζ : ℤ} (hζ0 : ζ ≠ 0) (hζ_le : 2 * |ζ| ≤ (B ^ m : ℤ)) :
    ‖Tterm B K₀ x₀ m ζ‖ ≤ (B : ℝ) ^ K₀ / (2 * |(ζ : ℝ)|) := by
  unfold Tterm
  rw [if_neg hζ0]
  split_ifs with hmk
  · have hmeq : m = K₀ := le_antisymm hmk hm
    have hζ_pos : (0 : ℝ) < |(ζ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hζ0)
    rw [norm_e, one_le_div (by positivity)]
    subst hmeq; exact_mod_cast hζ_le
  · rw [norm_mul, norm_e, mul_one]
    exact norm_prodG_le_div hB hm hζ0 hζ_le

/-- General masked Neumann operator `L_mask`: restricts `(j, ℓ)` to `mask j ℓ`. -/
noncomputable def L_mask (B : ℕ) (b : ℕ → ℕ) (K₀ K : ℕ)
    (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    (f : ℕ → ℤ → ℂ) (m : ℕ) (ζ : ℤ) : ℂ :=
  if K₀ < m ∧ m ≤ K ∧ ζ ≠ 0 ∧ 2 * |ζ| ≤ (B ^ m : ℤ) then
    ∑ j ∈ Finset.Ioc K₀ m, prodG B j m ζ *
      ∑' ℓ : ℤ, if mask m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
      else 0
  else 0

/-- Full Neumann operator `L_op` (`mask = True`). -/
noncomputable def L_op (B : ℕ) (b : ℕ → ℕ) (K₀ K : ℕ) (f : ℕ → ℤ → ℂ) : ℕ → ℤ → ℂ :=
  L_mask B b K₀ K (fun _ _ _ _ => True) f

/-- Good-path truncated operator `L_good`: `|j - κ(ζ)| ≤ T₀` and `|ℓ| ≤ L_freq`. -/
def GoodMask (B T₀ L_freq : ℕ) (_m : ℕ) (ζ : ℤ) (j : ℕ) (ℓ : ℤ) : Prop :=
  Int.natAbs ((j : ℤ) - (kappaScale B ζ : ℤ)) ≤ T₀ ∧ ℓ.natAbs ≤ L_freq

instance (B T₀ L_freq m : ℕ) (ζ : ℤ) (j : ℕ) (ℓ : ℤ) :
    Decidable (GoodMask B T₀ L_freq m ζ j ℓ) := by
  unfold GoodMask; infer_instance

noncomputable def L_good (B : ℕ) (b : ℕ → ℕ) (K₀ K T₀ L_freq : ℕ) (f : ℕ → ℤ → ℂ) : ℕ → ℤ → ℂ :=
  L_mask B b K₀ K (GoodMask B T₀ L_freq) f

noncomputable def L_bad (B : ℕ) (b : ℕ → ℕ) (K₀ K T₀ L_freq : ℕ) (f : ℕ → ℤ → ℂ) : ℕ → ℤ → ℂ :=
  L_mask B b K₀ K (fun m ζ j ℓ => ¬ GoodMask B T₀ L_freq m ζ j ℓ) f

/-- Unrolled step-down identity for ALL `m ≥ K₀` and ALL `ζ : ℤ`. -/
lemma Zchar_unrolled {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ : ℕ) (a₀ : ℤ) :
    let x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
    let Z : ℕ → ℤ → ℂ := fun m ζ => Zchar B b K₀ x₀ (m - K₀) ζ
    ∀ s : ℕ, ∀ ζ : ℤ,
      Z (K₀ + s) ζ = prodG B K₀ (K₀ + s) ζ * e ((ζ : ℝ) * x₀) +
        ∑ j ∈ Finset.Ioc K₀ (K₀ + s), prodG B j (K₀ + s) ζ *
          ∑' ℓ : ℤ, Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
            Z (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) := by
  dsimp only
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  set Z : ℕ → ℤ → ℂ := fun m ζ => Zchar B b K₀ x₀ (m - K₀) ζ
  intro s
  induction s with
  | zero =>
    intro ζ
    simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, prodG_self, one_mul, Nat.sub_self]
    unfold Zchar treePmf
    simp
  | succ s ih =>
    intro ζ
    have hstep := Zchar_step_down hB hb K₀ a₀ s ζ
    have hZ_s1 : Z (K₀ + (s + 1)) ζ = Zchar B b K₀ x₀ (s + 1) ζ := by
      dsimp [Z]; rw [Nat.add_sub_cancel_left]
    have hZ_s : Zchar B b K₀ x₀ s ζ = Zchar B b K₀ x₀ (K₀ + s - K₀) ζ := by
      rw [Nat.add_sub_cancel_left]
    change Z (K₀ + (s + 1)) ζ = _
    rw [hZ_s1, hstep, hZ_s, ih ζ]
    have hIoc : Finset.Ioc K₀ (K₀ + (s + 1)) = insert (K₀ + s + 1) (Finset.Ioc K₀ (K₀ + s)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : K₀ + s + 1 ∉ Finset.Ioc K₀ (K₀ + s) := by simp
    rw [hIoc, Finset.sum_insert hnotmem, ← Nat.add_assoc, prodG_self, one_mul,
      prodG_succ (Nat.le_add_right K₀ s), mul_add, Finset.mul_sum]
    have hprod_in : ∑ j ∈ Finset.Ioc K₀ (K₀ + s),
        gDir B ((ζ : ℝ) / (B : ℝ) ^ (K₀ + s + 1)) *
          (prodG B j (K₀ + s) ζ *
            ∑' ℓ : ℤ, Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              Z (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))) =
        ∑ j ∈ Finset.Ioc K₀ (K₀ + s),
          prodG B j (K₀ + s + 1) ζ *
            ∑' ℓ : ℤ, Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              Z (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, ← prodG_succ (Finset.mem_Ioc.mp hj).2]
    rw [hprod_in]
    have hZ_last : ∀ ℓ : ℤ, Zchar B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) s (redMod (B ^ (K₀ + s)) (ζ + ℓ * (Qscale B (b (K₀ + s + 1)) (K₀ + s + 1) : ℤ))) =
        Zchar B b K₀ x₀ (K₀ + s + 1 - 1 - K₀) (redMod (B ^ (K₀ + s + 1 - 1)) (ζ + ℓ * (Qscale B (b (K₀ + s + 1)) (K₀ + s + 1) : ℤ))) := by
      intro ℓ; simp [x₀]
    simp_rw [hZ_last]
    ring

/-- Fixed-point equation `Z = T + L_op Z` on `InDom B K₀ K`. -/
lemma Zchar_eq_T_add_L {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (a₀ : ℤ) :
    let x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
    let Z : ℕ → ℤ → ℂ := fun m ζ => Zchar B b K₀ x₀ (m - K₀) ζ
    ∀ m ζ, InDom B K₀ K m ζ → Z m ζ = Tterm B K₀ x₀ m ζ + L_op B b K₀ K Z m ζ := by
  dsimp only
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  set Z : ℕ → ℤ → ℂ := fun m ζ => Zchar B b K₀ x₀ (m - K₀) ζ
  intro m ζ ⟨hm_lo, hm_hi, hζ_le⟩
  by_cases hζ0 : ζ = 0
  · subst hζ0
    unfold L_op L_mask Tterm Z Zchar
    simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, add_zero,
      Int.cast_zero, zero_mul, e_zero, mul_one, ← Complex.ofReal_sum]
    rw [treePmf_sum_one (by omega) hb K₀ x₀]; simp
  · by_cases hmk : m ≤ K₀
    · have hmeq : m = K₀ := le_antisymm hmk hm_lo
      subst hmeq
      unfold L_op L_mask Tterm Z Zchar treePmf
      rw [if_neg hζ0, if_pos le_rfl, if_neg (by omega), add_zero, Nat.sub_self]
      simp
    · push Not at hmk
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm_lo
      have hu := Zchar_unrolled hB hb K₀ a₀ s ζ
      unfold L_op L_mask Tterm
      rw [if_neg hζ0, if_neg (not_le.mpr hmk), if_pos ⟨hmk, hm_hi, hζ0, hζ_le⟩]
      simpa using hu

/-- Helper: for `B ≥ 10^7`, `6000 * (4 + log B) / B ≤ 1 / 4`. -/
lemma op_contraction_const {B : ℕ} (hB : 10 ^ 7 ≤ B) :
    6000 * (4 + Real.log (B : ℝ)) / (B : ℝ) ≤ 1 / 4 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB7 : (10 ^ 7 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  -- `log B = log(10^7) + log(B / 10^7) ≤ 25 + (B / 10^7 - 1)` (actually `log(B / 10^7) ≤ B / 10^7` -> `log B ≤ 25 + B / 10^7`!)
  -- Even simpler: `log(B / 10^5) ≤ B / 10^5` and `log(10^5) ≤ 17 * log 2 ≤ 17`, so `log B ≤ 17 + B / 10^5`!
  -- Check: `6000 * (21 + B / 10^5) = 126000 + 0.06 * B ≤ 0.25 * B` since `0.19 * 10^7 = 1.9 * 10^6 ≥ 126000`!
  have hlog : Real.log (B : ℝ) ≤ 17 + (B : ℝ) / 100000 := by
    have h1 : Real.log (B : ℝ) = Real.log 100000 + Real.log ((B : ℝ) / 100000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h2 : Real.log ((B : ℝ) / 100000) ≤ (B : ℝ) / 100000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : Real.log 100000 ≤ 17 := by
      have : (100000 : ℝ) ≤ (2 : ℝ) ^ 17 := by norm_num
      calc Real.log 100000 ≤ Real.log ((2 : ℝ) ^ 17) := Real.log_le_log (by norm_num) this
        _ = 17 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 17 * 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = 17 := by ring
    linarith
  rw [div_le_iff₀ hB_pos]
  nlinarith

/-- Sum of `‖prodG B j m ζ‖ * wNorm (lam_j / B) (Psi_hat (lam_j) (ζ / B^j))` over `j ∈ Ioc K₀ m`
is at most `6000 * (4 + log B) / B ≤ 1 / 4` (Lemma 3.2(3)). -/
lemma sum_prodG_wNorm_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    {K₀ m : ℕ} (hm : K₀ < m) {ζ : ℤ} (hζ0 : ζ ≠ 0) (hζ_le : 2 * |ζ| ≤ (B ^ m : ℤ)) :
    ∑ j ∈ Finset.Ioc K₀ m,
      ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
        (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) ≤
      6000 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
  have hB2 : 2 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1.le
  set κ := kappaScale B ζ
  have hκ := kappaScale_bounds hB2 hζ0
  let C_log : ℝ := (4 + Real.log (B : ℝ)) / (B : ℝ)
  have hC_nn : 0 ≤ C_log := by positivity
  -- Split `Ioc K₀ m` into 3 regions: `j < κ`, `j ∈ {κ, κ + 1}`, `j ≥ κ + 2`
  let S_lo := (Finset.Ioc K₀ m).filter (fun j => j < κ)
  let S_mid := (Finset.Ioc K₀ m).filter (fun j => j = κ ∨ j = κ + 1)
  let S_hi := (Finset.Ioc K₀ m).filter (fun j => κ + 2 ≤ j)
  let term : ℕ → ℝ := fun j =>
    ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
      (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))
  have hterm_nn : ∀ j, 0 ≤ term j := fun j => by
    dsimp [term]
    have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
    exact mul_nonneg (norm_nonneg _) (wNorm_nonneg (by positivity) _)
  have hpart : ∑ j ∈ Finset.Ioc K₀ m, term j ≤
      (∑ j ∈ S_lo, term j) + (∑ j ∈ S_mid, term j) + (∑ j ∈ S_hi, term j) := by
    have h_un : ∀ A B : Finset ℕ, ∑ j ∈ A ∪ B, term j ≤ (∑ j ∈ A, term j) + ∑ j ∈ B, term j := fun A B => by
      linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := term),
        Finset.sum_nonneg (fun j (_ : j ∈ A ∩ B) => hterm_nn j)]
    have hsub : Finset.Ioc K₀ m ⊆ S_lo ∪ (S_mid ∪ S_hi) := by
      intro j hj
      simp only [S_lo, S_mid, S_hi, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : j < κ
      · exact Or.inl ⟨hj, h1⟩
      · by_cases h2 : j = κ ∨ j = κ + 1
        · exact Or.inr (Or.inl ⟨hj, h2⟩)
        · exact Or.inr (Or.inr ⟨hj, by omega⟩)
    calc ∑ j ∈ Finset.Ioc K₀ m, term j
        ≤ ∑ j ∈ S_lo ∪ (S_mid ∪ S_hi), term j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hterm_nn j)
      _ ≤ (∑ j ∈ S_lo, term j) + ∑ j ∈ S_mid ∪ S_hi, term j := h_un S_lo (S_mid ∪ S_hi)
      _ ≤ (∑ j ∈ S_lo, term j) + ((∑ j ∈ S_mid, term j) + ∑ j ∈ S_hi, term j) := by
          gcongr; exact h_un S_mid S_hi
      _ = _ := by ring
  -- Geometric sum helper `∑_{t < n} (1 / B)^t ≤ 2`
  have hgeom2 : ∀ n : ℕ, ∑ t ∈ Finset.range n, (1 / (B : ℝ)) ^ t ≤ 2 := by
    intro n
    have hlt1 : (1 / (B : ℝ)) < 1 := by rw [div_lt_one hB_pos]; exact hB1
    rw [geom_sum_eq hlt1.ne]
    have hnum : 1 - (1 / (B : ℝ)) ^ n ≤ 1 := by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ)) n]
    have hden : 1 / 2 ≤ 1 - 1 / (B : ℝ) := by
      have : 1 / (B : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hB2)
      linarith
    have hrew : ((1 / (B : ℝ)) ^ n - 1) / (1 / (B : ℝ) - 1) = (1 - (1 / (B : ℝ)) ^ n) / (1 - 1 / (B : ℝ)) := by
      rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]
    rw [hrew]
    calc (1 - (1 / (B : ℝ)) ^ n) / (1 - 1 / (B : ℝ))
        ≤ 1 / (1 / 2) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
      _ = 2 := by norm_num
  -- 1. Low region `j < κ`: `‖prodG‖ ≤ B^j / (2|ζ|) ≤ B^(j - (κ - 1))`, `wNorm ≤ 1280 * C_log`
  have hlo_bd : ∑ j ∈ S_lo, term j ≤ 2560 * C_log := by
    have hterm_lo : ∀ j ∈ S_lo, term j ≤ (1280 * C_log) * (1 / (B : ℝ)) ^ (κ - 1 - j) := by
      intro j hj
      have hjm := Finset.mem_filter.mp hj
      have hj_le_m : j ≤ m := (Finset.mem_Ioc.mp hjm.1).2
      have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
      have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
      have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
      have hpg := norm_prodG_le_div hB2 hj_le_m hζ0 hζ_le
      have hpow_le : (B : ℝ) ^ j / (2 * |(ζ : ℝ)|) ≤ (1 / (B : ℝ)) ^ (κ - 1 - j) := by
        have h1 : (B : ℝ) ^ j / (2 * |(ζ : ℝ)|) ≤ (B : ℝ) ^ j / (B : ℝ) ^ (κ - 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hκ.1.le
        refine le_trans h1 (le_of_eq ?_)
        have heq : κ - 1 = j + (κ - 1 - j) := by omega
        conv_lhs => rw [heq, pow_add]
        rw [one_div_pow, div_eq_mul_inv, mul_inv]
        field_simp [show (B : ℝ) ^ j ≠ 0 by positivity, show (B : ℝ) ^ (κ - 1 - j) ≠ 0 by positivity]
      calc term j ≤ ((1 / (B : ℝ)) ^ (κ - 1 - j)) * (1280 * C_log) :=
            mul_le_mul (le_trans hpg hpow_le) (by simpa [C_log, mul_div_assoc] using hPsi.2.2.1)
              (wNorm_nonneg (by positivity) _) (by positivity)
        _ = (1280 * C_log) * (1 / (B : ℝ)) ^ (κ - 1 - j) := mul_comm _ _
    calc ∑ j ∈ S_lo, term j
        ≤ ∑ j ∈ S_lo, (1280 * C_log) * (1 / (B : ℝ)) ^ (κ - 1 - j) := Finset.sum_le_sum hterm_lo
      _ = (1280 * C_log) * ∑ j ∈ S_lo, (1 / (B : ℝ)) ^ (κ - 1 - j) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1280 * C_log) * ∑ t ∈ Finset.range κ, (1 / (B : ℝ)) ^ t := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hinj : Set.InjOn (fun j : ℕ => κ - 1 - j) (S_lo : Set ℕ) := by
            intro a ha b hb hab
            have ha' : a < κ := (Finset.mem_filter.mp ha).2
            have hb' : b < κ := (Finset.mem_filter.mp hb).2
            dsimp at hab; omega
          rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro t ht; rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
          have hj' : j < κ := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_range]; omega
      _ ≤ (1280 * C_log) * 2 := mul_le_mul_of_nonneg_left (hgeom2 κ) (by positivity)
      _ = 2560 * C_log := by ring
  -- 2. Mid region `j ∈ {κ, κ + 1}`: at most 2 terms, each ≤ `1280 * C_log`
  have hmid_bd : ∑ j ∈ S_mid, term j ≤ 2560 * C_log := by
    have hcard : S_mid.card ≤ 2 := by
      have hsub : S_mid ⊆ {κ, κ + 1} := fun j hj => by
        have := (Finset.mem_filter.mp hj).2; simp [this]
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    calc ∑ j ∈ S_mid, term j
        ≤ ∑ _j ∈ S_mid, (1280 * C_log) := Finset.sum_le_sum fun j _ => by
          have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
          have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
          have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
          calc term j ≤ 1 * (1280 * C_log) :=
                mul_le_mul (norm_prodG_le_one (by omega) j m ζ) (by simpa [C_log, mul_div_assoc] using hPsi.2.2.1)
                  (wNorm_nonneg (by positivity) _) zero_le_one
            _ = 1280 * C_log := one_mul _
      _ = (S_mid.card : ℝ) * (1280 * C_log) := by simp [nsmul_eq_mul]
      _ ≤ 2 * (1280 * C_log) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2560 * C_log := by ring
  -- 3. High region `j ≥ κ + 2`: `distT(ζ / B^j) ≤ |ζ| / B^j ≤ (1/2) * B^(κ - j) ≤ 1 / (2 B^2) < 1 / (4 B)`!
  have hhi_bd : ∑ j ∈ S_hi, term j ≤ 880 * C_log := by
    have hterm_hi : ∀ j ∈ S_hi, term j ≤ (8192 * C_log / (B : ℝ)) * (1 / (B : ℝ)) ^ (j - (κ + 2)) := by
      intro j hj
      have hj_ge : κ + 2 ≤ j := (Finset.mem_filter.mp hj).2
      have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
      have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
      have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
      have habs_le : |(ζ : ℝ) / (B : ℝ) ^ j| ≤ (1 / 2) * (1 / (B : ℝ)) ^ (j - κ) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) ^ j)]
        have heq : j = κ + (j - κ) := by omega
        calc |(ζ : ℝ)| / (B : ℝ) ^ j
            ≤ ((B : ℝ) ^ κ / 2) / (B : ℝ) ^ j := div_le_div_of_nonneg_right (by linarith [hκ.2]) (by positivity)
          _ = (1 / 2) * (1 / (B : ℝ)) ^ (j - κ) := by
              conv_lhs => rw [heq, pow_add]
              rw [one_div_pow]
              field_simp [show (B : ℝ) ^ κ ≠ 0 by positivity, show (B : ℝ) ^ (j - κ) ≠ 0 by positivity]
      have hdt_le : distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ (1 / 2) * (1 / (B : ℝ)) ^ (j - κ) :=
        le_trans (distT_le_abs _) habs_le
      have hdt_small : distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ 1 / (4 * (B : ℝ)) := by
        have hpow2 : (1 / (B : ℝ)) ^ (j - κ) ≤ (1 / (B : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hB_pos]; exact hB1.le) (by omega)
        have hB4 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        calc distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ (1 / 2) * (1 / (B : ℝ)) ^ 2 := by nlinarith
          _ = 1 / (2 * (B : ℝ) ^ 2) := by ring
          _ ≤ 1 / (4 * (B : ℝ)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hPsi_small := hPsi.2.2.2 hdt_small
      have hB_dt : (B : ℝ) * distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ (1 / (2 * (B : ℝ))) * (1 / (B : ℝ)) ^ (j - (κ + 2)) := by
        have heq : j - κ = (j - (κ + 2)) + 2 := by omega
        calc (B : ℝ) * distT ((ζ : ℝ) / (B : ℝ) ^ j)
            ≤ (B : ℝ) * ((1 / 2) * (1 / (B : ℝ)) ^ (j - κ)) := mul_le_mul_of_nonneg_left hdt_le hB_pos.le
          _ = (1 / (2 * (B : ℝ))) * (1 / (B : ℝ)) ^ (j - (κ + 2)) := by
              conv_lhs => rw [heq, pow_add]
              field_simp [hB_pos.ne']
      calc term j ≤ 1 * (16384 * ((B : ℝ) * distT ((ζ : ℝ) / (B : ℝ) ^ j)) * C_log) :=
            mul_le_mul (norm_prodG_le_one (by omega) j m ζ) (by simpa [C_log, mul_div_assoc] using hPsi_small)
              (wNorm_nonneg (by positivity) _) zero_le_one
        _ ≤ 16384 * ((1 / (2 * (B : ℝ))) * (1 / (B : ℝ)) ^ (j - (κ + 2))) * C_log := by
            rw [one_mul]; gcongr
        _ = (8192 * C_log / (B : ℝ)) * (1 / (B : ℝ)) ^ (j - (κ + 2)) := by ring
    calc ∑ j ∈ S_hi, term j
        ≤ ∑ j ∈ S_hi, (8192 * C_log / (B : ℝ)) * (1 / (B : ℝ)) ^ (j - (κ + 2)) := Finset.sum_le_sum hterm_hi
      _ = (8192 * C_log / (B : ℝ)) * ∑ j ∈ S_hi, (1 / (B : ℝ)) ^ (j - (κ + 2)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (8192 * C_log / (B : ℝ)) * ∑ t ∈ Finset.range (m + 1), (1 / (B : ℝ)) ^ t := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hinj : Set.InjOn (fun j : ℕ => j - (κ + 2)) (S_hi : Set ℕ) := by
            intro a ha b hb hab
            have ha' : κ + 2 ≤ a := (Finset.mem_filter.mp ha).2
            have hb' : κ + 2 ≤ b := (Finset.mem_filter.mp hb).2
            dsimp at hab; omega
          rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro t ht; rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
          have hj' : j ≤ m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1).2
          rw [Finset.mem_range]; omega
      _ ≤ (8192 * C_log / (B : ℝ)) * 2 := mul_le_mul_of_nonneg_left (hgeom2 (m + 1)) (by positivity)
      _ ≤ 880 * C_log := by
          have hB7 : (10 ^ 7 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          have : 16384 / (B : ℝ) ≤ 880 := by rw [div_le_iff₀ hB_pos]; linarith
          calc (8192 * C_log / (B : ℝ)) * 2 = (16384 / (B : ℝ)) * C_log := by ring
            _ ≤ 880 * C_log := mul_le_mul_of_nonneg_right this hC_nn
  linarith [show 2560 * C_log + 2560 * C_log + 880 * C_log = 6000 * (4 + Real.log (B : ℝ)) / (B : ℝ) by dsimp [C_log]; ring]

/-- Operator bound for any `L_mask` when `∀ m ζ, InDom B K₀ K m ζ → ‖f m ζ‖ ≤ M`:
`‖L_mask f m ζ‖ ≤ (1 / 4) * M`. -/
lemma norm_L_mask_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    {f : ℕ → ℤ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ m ζ, InDom B K₀ K m ζ → ‖f m ζ‖ ≤ M)
    (m : ℕ) (ζ : ℤ) :
    ‖L_mask B b K₀ K mask f m ζ‖ ≤ (1 / 4 : ℝ) * M := by
  unfold L_mask
  split_ifs with hcond
  · rcases hcond with ⟨hm_lo, hm_hi, hζ0, hζ_le⟩
    have hterm : ∀ j ∈ Finset.Ioc K₀ m,
        ‖prodG B j m ζ * ∑' ℓ : ℤ,
          if mask m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
          else 0‖ ≤
        (‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
          (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) * M := by
      intro j hj
      have hj_lo : K₀ < j := (Finset.mem_Ioc.mp hj).1
      have hj_hi : j ≤ m := (Finset.mem_Ioc.mp hj).2
      have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
      have hlam0 : 0 < lamScale B (b j) j := lamScale_pos (by omega) (hb j) j
      have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
      have hsumm_n := summable_norm_of_wSummable (by positivity) hPsi.1
      have hpt : ∀ ℓ : ℤ, ‖if mask m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
          else 0‖ ≤ ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖ * M := by
        intro ℓ
        split_ifs
        · rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact hf (j - 1) _ ⟨by omega, by omega, redMod_abs_le (Nat.one_le_pow _ _ (by omega)) _⟩
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hM
      have hsumm_lhs : Summable (fun ℓ : ℤ => ‖if mask m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
          else 0‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsumm_n.mul_right M)
      rw [norm_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc ‖∑' ℓ : ℤ, if mask m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
            else 0‖
          ≤ ∑' ℓ : ℤ, ‖if mask m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
            else 0‖ := norm_tsum_le_tsum_norm hsumm_lhs
        _ ≤ ∑' ℓ : ℤ, ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖ * M :=
            Summable.tsum_le_tsum hpt hsumm_lhs (hsumm_n.mul_right M)
        _ = (∑' ℓ : ℤ, ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖) * M := tsum_mul_right
        _ ≤ wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) * M :=
            mul_le_mul_of_nonneg_right (tsum_norm_le_wNorm (by positivity) hPsi.1) hM
    calc ‖∑ j ∈ Finset.Ioc K₀ m, prodG B j m ζ * ∑' ℓ : ℤ,
            if mask m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
            else 0‖
        ≤ ∑ j ∈ Finset.Ioc K₀ m, ‖prodG B j m ζ * ∑' ℓ : ℤ,
            if mask m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ioc K₀ m, (‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) * M :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Ioc K₀ m, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (6000 * (4 + Real.log (B : ℝ)) / (B : ℝ)) * M :=
          mul_le_mul_of_nonneg_right (sum_prodG_wNorm_le hB hb hm_lo hζ0 hζ_le) hM
      _ ≤ (1 / 4 : ℝ) * M := mul_le_mul_of_nonneg_right (op_contraction_const hB) hM
  · rw [norm_zero]; positivity

/-- Linearity and splitting `L_op f = L_good f + L_bad f`. -/
lemma L_mask_sub {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    (f g : ℕ → ℤ → ℂ) (hf : ∀ m ζ, ‖f m ζ‖ ≤ 1) (hg : ∀ m ζ, ‖g m ζ‖ ≤ 1) (m : ℕ) (ζ : ℤ) :
    L_mask B b K₀ K mask (fun m' ζ' => f m' ζ' - g m' ζ') m ζ =
      L_mask B b K₀ K mask f m ζ - L_mask B b K₀ K mask g m ζ := by
  unfold L_mask
  split_ifs with hcond
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub]
    congr 1
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
    have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
    have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
    have hsumm_n := summable_norm_of_wSummable (by positivity) hPsi.1
    have hsf : Summable (fun ℓ : ℤ => if mask m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
        split_ifs
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf _ _)
        · rw [norm_zero]; exact norm_nonneg _) hsumm_n)
    have hsg : Summable (fun ℓ : ℤ => if mask m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          g (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
        split_ifs
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg _ _)
        · rw [norm_zero]; exact norm_nonneg _) hsumm_n)
    rw [← hsf.tsum_sub hsg]
    congr 1; funext ℓ; split_ifs <;> ring
  · ring

lemma L_op_eq_add {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K T₀ L_freq : ℕ) (f : ℕ → ℤ → ℂ) (hf : ∀ m ζ, ‖f m ζ‖ ≤ 1) (m : ℕ) (ζ : ℤ) :
    L_op B b K₀ K f m ζ = L_good B b K₀ K T₀ L_freq f m ζ + L_bad B b K₀ K T₀ L_freq f m ζ := by
  unfold L_op L_good L_bad L_mask
  split_ifs with hcond
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
    have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
    have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
    have hsumm_n := summable_norm_of_wSummable (by positivity) hPsi.1
    have hs1 : Summable (fun ℓ : ℤ => if GoodMask B T₀ L_freq m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
        split_ifs
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hf _ _)
        · rw [norm_zero]; exact norm_nonneg _) hsumm_n)
    have hs2 : Summable (fun ℓ : ℤ => if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
        by_cases hgm : GoodMask B T₀ L_freq m ζ j ℓ
        · simp [hgm]
        · simp only [hgm, not_false_eq_true, ↓reduceIte, norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hf _ _)) hsumm_n)
    rw [← hs1.tsum_add hs2]
    congr 1; funext ℓ; by_cases hm : GoodMask B T₀ L_freq m ζ j ℓ <;> simp [hm]
  · ring

/-- Lemma 3.2(4): Tail norm bound on `L_bad` (scale jumps `|j - κ| > T₀` + frequency tails `|ℓ| > L_freq`). -/
lemma norm_L_bad_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} {s_max : ℕ}
    (hb : ∀ k, 2 ≤ b k ∧ b k ≤ s_max) (K₀ K T₀ L_freq : ℕ) (hT₀ : 2 ≤ T₀) (hL : 1 ≤ L_freq)
    {f : ℕ → ℤ → ℂ} (hf : ∀ m ζ, ‖f m ζ‖ ≤ 1) (m : ℕ) (ζ : ℤ) :
    ‖L_bad B b K₀ K T₀ L_freq f m ζ‖ ≤
      20000 * (1 / (B : ℝ)) ^ (T₀ - 1) * (4 + Real.log (B : ℝ)) / (B : ℝ) +
        ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 := by
  have hB2 : 2 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1.le
  unfold L_bad L_mask
  split_ifs with hcond
  · rcases hcond with ⟨hm_lo, hm_hi, hζ0, hζ_le⟩
    set κ := kappaScale B ζ
    have hκ := kappaScale_bounds hB2 hζ0
    let C_log : ℝ := (4 + Real.log (B : ℝ)) / (B : ℝ)
    have hC_nn : 0 ≤ C_log := by positivity
    -- Split `j ∈ Ioc K₀ m` into `|j - κ| > T₀` (jump tail) and `|j - κ| ≤ T₀` (frequency tail only!)
    let S_jump := (Finset.Ioc K₀ m).filter (fun j : ℕ => T₀ < Int.natAbs ((j : ℤ) - (κ : ℤ)))
    let S_stay := (Finset.Ioc K₀ m).filter (fun j : ℕ => Int.natAbs ((j : ℤ) - (κ : ℤ)) ≤ T₀)
    have hsplit_sum : ∑ j ∈ Finset.Ioc K₀ m, prodG B j m ζ * ∑' ℓ : ℤ,
        (if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
          Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
            f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) =
        (∑ j ∈ S_jump, prodG B j m ζ * ∑' ℓ : ℤ,
          if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) +
        (∑ j ∈ S_stay, prodG B j m ζ * ∑' ℓ : ℤ,
          if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) := by
      have := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc K₀ m)
        (fun j : ℕ => T₀ < Int.natAbs ((j : ℤ) - (κ : ℤ)))
        (fun j => prodG B j m ζ * ∑' ℓ : ℤ,
          if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0)).symm
      simpa [S_jump, S_stay, not_lt] using this
    rw [hsplit_sum]
    apply le_trans (norm_add_le _ _)
    apply add_le_add
    · -- Part 1: Scale-jump tail `|j - κ| > T₀` (either `j + T₀ < κ` or `κ + T₀ < j`)
      have hgeom2 : ∀ n : ℕ, ∑ t ∈ Finset.range n, (1 / (B : ℝ)) ^ t ≤ 2 := by
        intro n
        have hlt1 : (1 / (B : ℝ)) < 1 := by rw [div_lt_one hB_pos]; exact hB1
        rw [geom_sum_eq hlt1.ne]
        have hrew : ((1 / (B : ℝ)) ^ n - 1) / (1 / (B : ℝ) - 1) = (1 - (1 / (B : ℝ)) ^ n) / (1 - 1 / (B : ℝ)) := by
          rw [← neg_sub (1 : ℝ), ← neg_sub (1 : ℝ), neg_div_neg_eq]
        rw [hrew]
        have hnum : 1 - (1 / (B : ℝ)) ^ n ≤ 1 := by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (B : ℝ)) n]
        have hden : 1 / 2 ≤ 1 - 1 / (B : ℝ) := by
          have : 1 / (B : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hB2)
          linarith
        calc (1 - (1 / (B : ℝ)) ^ n) / (1 - 1 / (B : ℝ)) ≤ 1 / (1 / 2) :=
              div_le_div₀ (by norm_num) hnum (by norm_num) hden
          _ = 2 := by norm_num
      let S_jlo := S_jump.filter (fun j => j < κ)
      let S_jhi := S_jump.filter (fun j => κ ≤ j)
      have hper_j : ∀ j ∈ S_jump,
          ‖prodG B j m ζ * ∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ ≤
          ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) := by
        intro j _
        have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j).1 j
        have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j).1 j
        have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
        have hsumm_n := summable_norm_of_wSummable (by positivity) hPsi.1
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hpt : ∀ ℓ : ℤ, ‖if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ ≤
            ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖ := by
          intro ℓ; by_cases hgm : GoodMask B T₀ L_freq m ζ j ℓ
          · simp [hgm]
          · simp only [hgm, not_false_eq_true, ↓reduceIte, norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (hf _ _)
        have hsumm_l := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsumm_n
        exact le_trans (norm_tsum_le_tsum_norm hsumm_l)
          (le_trans (Summable.tsum_le_tsum hpt hsumm_l hsumm_n) (tsum_norm_le_wNorm (by positivity) hPsi.1))
      have hsplit_j : ∑ j ∈ S_jump, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) =
          (∑ j ∈ S_jlo, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) +
          (∑ j ∈ S_jhi, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) := by
        simpa [S_jlo, S_jhi, not_lt] using (Finset.sum_filter_add_sum_filter_not S_jump (fun j => j < κ) _).symm
      have hjlo_bd : ∑ j ∈ S_jlo, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) ≤
          2560 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log := by
        have hterm : ∀ j ∈ S_jlo,
            ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) ≤
            (1280 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * (1 / (B : ℝ)) ^ (κ - T₀ - j) := by
          intro j hj
          have h1 := Finset.mem_filter.mp hj
          have h2 := Finset.mem_filter.mp h1.1
          have hj_le_m : j ≤ m := (Finset.mem_Ioc.mp h2.1).2
          have hj_lt : j + T₀ < κ := by omega
          have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j).1 j
          have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j).1 j
          have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
          have hpg := norm_prodG_le_div hB2 hj_le_m hζ0 hζ_le
          have hpow : (B : ℝ) ^ j / (2 * |(ζ : ℝ)|) ≤ (1 / (B : ℝ)) ^ (T₀ - 1) * (1 / (B : ℝ)) ^ (κ - T₀ - j) := by
            have hdiv : (B : ℝ) ^ j / (2 * |(ζ : ℝ)|) ≤ (B : ℝ) ^ j / (B : ℝ) ^ (κ - 1) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hκ.1.le
            refine le_trans hdiv (le_of_eq ?_)
            have heq : κ - 1 = j + ((T₀ - 1) + (κ - T₀ - j)) := by omega
            conv_lhs => rw [heq, pow_add, pow_add]
            rw [one_div_pow, one_div_pow]
            field_simp [show (B : ℝ) ^ j ≠ 0 by positivity,
              show (B : ℝ) ^ (T₀ - 1) ≠ 0 by positivity,
              show (B : ℝ) ^ (κ - T₀ - j) ≠ 0 by positivity]
          calc ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                  (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))
              ≤ ((1 / (B : ℝ)) ^ (T₀ - 1) * (1 / (B : ℝ)) ^ (κ - T₀ - j)) * (1280 * C_log) :=
                mul_le_mul (le_trans hpg hpow) (by simpa [C_log, mul_div_assoc] using hPsi.2.2.1)
                  (wNorm_nonneg (by positivity) _) (by positivity)
            _ = (1280 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * (1 / (B : ℝ)) ^ (κ - T₀ - j) := by ring
        calc ∑ j ∈ S_jlo, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))
            ≤ ∑ j ∈ S_jlo, (1280 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * (1 / (B : ℝ)) ^ (κ - T₀ - j) :=
              Finset.sum_le_sum hterm
          _ = (1280 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * ∑ j ∈ S_jlo, (1 / (B : ℝ)) ^ (κ - T₀ - j) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (1280 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * ∑ t ∈ Finset.range (κ + 1), (1 / (B : ℝ)) ^ t := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hinj : Set.InjOn (fun j : ℕ => κ - T₀ - j) (S_jlo : Set ℕ) := by
                intro a ha b hb hab
                have ha1 := Finset.mem_filter.mp ha
                have ha2 := Finset.mem_filter.mp ha1.1
                have hb1 := Finset.mem_filter.mp hb
                have hb2 := Finset.mem_filter.mp hb1.1
                have ha' : a + T₀ < κ := by omega
                have hb' : b + T₀ < κ := by omega
                dsimp at hab; omega
              rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro t ht; rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
              rw [Finset.mem_range]; omega
          _ ≤ (1280 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * 2 :=
              mul_le_mul_of_nonneg_left (hgeom2 (κ + 1)) (by positivity)
          _ = 2560 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log := by ring
      have hjhi_bd : ∑ j ∈ S_jhi, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) ≤
          16384 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log := by
        have hterm : ∀ j ∈ S_jhi,
            ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) ≤
            (8192 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * (1 / (B : ℝ)) ^ (j - κ - T₀) := by
          intro j hj
          have h1 := Finset.mem_filter.mp hj
          have h2 := Finset.mem_filter.mp h1.1
          have hj_gt : κ + T₀ < j := by omega
          have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j).1 j
          have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j).1 j
          have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
          have habs_le : |(ζ : ℝ) / (B : ℝ) ^ j| ≤ (1 / 2) * (1 / (B : ℝ)) ^ (j - κ) := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (B : ℝ) ^ j)]
            have heq : j = κ + (j - κ) := by omega
            calc |(ζ : ℝ)| / (B : ℝ) ^ j
                ≤ ((B : ℝ) ^ κ / 2) / (B : ℝ) ^ j :=
                  div_le_div_of_nonneg_right (by linarith [hκ.2]) (by positivity)
              _ = (1 / 2) * (1 / (B : ℝ)) ^ (j - κ) := by
                  conv_lhs => rw [heq, pow_add]
                  rw [one_div_pow]
                  field_simp [show (B : ℝ) ^ κ ≠ 0 by positivity, show (B : ℝ) ^ (j - κ) ≠ 0 by positivity]
          have hdt_le : distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ (1 / 2) * (1 / (B : ℝ)) ^ (j - κ) :=
            le_trans (distT_le_abs _) habs_le
          have hdt_small : distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ 1 / (4 * (B : ℝ)) := by
            have hpow2 : (1 / (B : ℝ)) ^ (j - κ) ≤ (1 / (B : ℝ)) ^ 2 :=
              pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hB_pos]; exact hB1.le) (by omega)
            have hB4 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
            calc distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤ (1 / 2) * (1 / (B : ℝ)) ^ 2 := by nlinarith
              _ = 1 / (2 * (B : ℝ) ^ 2) := by ring
              _ ≤ 1 / (4 * (B : ℝ)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have hPsi_small := hPsi.2.2.2 hdt_small
          have hB_dt : (B : ℝ) * distT ((ζ : ℝ) / (B : ℝ) ^ j) ≤
              (1 / 2) * (1 / (B : ℝ)) ^ (T₀ - 1) * (1 / (B : ℝ)) ^ (j - κ - T₀) := by
            have heq : j - κ = 1 + (T₀ - 1) + (j - κ - T₀) := by omega
            calc (B : ℝ) * distT ((ζ : ℝ) / (B : ℝ) ^ j)
                ≤ (B : ℝ) * ((1 / 2) * (1 / (B : ℝ)) ^ (j - κ)) := mul_le_mul_of_nonneg_left hdt_le hB_pos.le
              _ = (1 / 2) * (1 / (B : ℝ)) ^ (T₀ - 1) * (1 / (B : ℝ)) ^ (j - κ - T₀) := by
                  conv_lhs => rw [heq, pow_add, pow_add, pow_one]
                  field_simp [hB_pos.ne']
          calc ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                  (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))
              ≤ 1 * (16384 * ((B : ℝ) * distT ((ζ : ℝ) / (B : ℝ) ^ j)) * C_log) :=
                mul_le_mul (norm_prodG_le_one (by omega) j m ζ) (by simpa [C_log, mul_div_assoc] using hPsi_small)
                  (wNorm_nonneg (by positivity) _) zero_le_one
            _ ≤ 16384 * ((1 / 2) * (1 / (B : ℝ)) ^ (T₀ - 1) * (1 / (B : ℝ)) ^ (j - κ - T₀)) * C_log := by
                rw [one_mul]; gcongr
            _ = (8192 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * (1 / (B : ℝ)) ^ (j - κ - T₀) := by ring
        calc ∑ j ∈ S_jhi, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))
            ≤ ∑ j ∈ S_jhi, (8192 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * (1 / (B : ℝ)) ^ (j - κ - T₀) :=
              Finset.sum_le_sum hterm
          _ = (8192 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * ∑ j ∈ S_jhi, (1 / (B : ℝ)) ^ (j - κ - T₀) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (8192 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * ∑ t ∈ Finset.range (m + 1), (1 / (B : ℝ)) ^ t := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hinj : Set.InjOn (fun j : ℕ => j - κ - T₀) (S_jhi : Set ℕ) := by
                intro a ha b hb hab
                have ha1 := Finset.mem_filter.mp ha
                have ha2 := Finset.mem_filter.mp ha1.1
                have hb1 := Finset.mem_filter.mp hb
                have hb2 := Finset.mem_filter.mp hb1.1
                have ha' : κ + T₀ < a := by omega
                have hb' : κ + T₀ < b := by omega
                dsimp at hab; omega
              rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro t ht; rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
              have hj_le : j ≤ m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2
              rw [Finset.mem_range]; omega
          _ ≤ (8192 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log) * 2 :=
              mul_le_mul_of_nonneg_left (hgeom2 (m + 1)) (by positivity)
          _ = 16384 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log := by ring
      calc ‖∑ j ∈ S_jump, prodG B j m ζ * ∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖
          ≤ ∑ j ∈ S_jump, ‖prodG B j m ζ * ∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ S_jump, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) :=
            Finset.sum_le_sum hper_j
        _ = (∑ j ∈ S_jlo, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) +
            (∑ j ∈ S_jhi, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) := hsplit_j
        _ ≤ 2560 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log + 16384 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log :=
            add_le_add hjlo_bd hjhi_bd
        _ ≤ 20000 * (1 / (B : ℝ)) ^ (T₀ - 1) * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
            have hnn : 0 ≤ (1 / (B : ℝ)) ^ (T₀ - 1) * C_log := by positivity
            have h1 : 2560 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log + 16384 * (1 / (B : ℝ)) ^ (T₀ - 1) * C_log =
                18944 * ((1 / (B : ℝ)) ^ (T₀ - 1) * C_log) := by ring
            have h2 : 20000 * (1 / (B : ℝ)) ^ (T₀ - 1) * (4 + Real.log (B : ℝ)) / (B : ℝ) =
                20000 * ((1 / (B : ℝ)) ^ (T₀ - 1) * C_log) := by dsimp [C_log]; ring
            linarith
    · -- Part 2: Frequency tail (`|j - κ| ≤ T₀`, so `¬ GoodMask` means `L_freq < ℓ.natAbs`!)
      have hterm_f : ∀ j ∈ S_stay,
          ‖prodG B j m ζ * ∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
            Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
              f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ ≤
          ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 *
            (‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) := by
        intro j hj
        have hstay : Int.natAbs ((j : ℤ) - (κ : ℤ)) ≤ T₀ := (Finset.mem_filter.mp hj).2
        have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j).1 j
        have hlam0 : 0 < lamScale B (b j) j := lamScale_pos (by omega) (hb j).1 j
        have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
        have htail := tail_sum_le_wNorm (by positivity : 0 < lamScale B (b j) j / (B : ℝ)) hPsi.1 L_freq hL
        have hcoef : 1 / ((L_freq : ℝ) * (lamScale B (b j) j / (B : ℝ))) ^ 2 ≤
            ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 := by
          have hlam_ge : 1 / (s_max : ℝ) ≤ lamScale B (b j) j := by
            have hbk_le : (b j : ℝ) ≤ (s_max : ℝ) := by exact_mod_cast (hb j).2
            have hbk_pos : (0 : ℝ) < (b j : ℝ) := by exact_mod_cast (by have := (hb j).1; omega : 0 < b j)
            exact le_trans (one_div_le_one_div_of_le hbk_pos hbk_le) hlam.1.le
          have hs_pos : (0 : ℝ) < (s_max : ℝ) := by exact_mod_cast (by have := (hb j).1; have := (hb j).2; omega : 0 < s_max)
          have hL_pos : (0 : ℝ) < (L_freq : ℝ) := by positivity
          have h1 : (L_freq : ℝ) / ((s_max : ℝ) * (B : ℝ)) ≤ (L_freq : ℝ) * (lamScale B (b j) j / (B : ℝ)) := by
            calc (L_freq : ℝ) / ((s_max : ℝ) * (B : ℝ)) = (L_freq : ℝ) * ((1 / (s_max : ℝ)) / (B : ℝ)) := by ring
              _ ≤ (L_freq : ℝ) * (lamScale B (b j) j / (B : ℝ)) := by gcongr
          calc 1 / ((L_freq : ℝ) * (lamScale B (b j) j / (B : ℝ))) ^ 2
              ≤ 1 / ((L_freq : ℝ) / ((s_max : ℝ) * (B : ℝ))) ^ 2 :=
                one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)
            _ = ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 := by
                field_simp [hL_pos.ne', hs_pos.ne', hB_pos.ne']
        have hsumm_n := summable_norm_of_wSummable (by positivity) hPsi.1
        have hpt : ∀ ℓ : ℤ, ‖if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ ≤
            if L_freq < ℓ.natAbs then ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖ else 0 := by
          intro ℓ
          by_cases hℓ : L_freq < ℓ.natAbs
          · rw [if_pos hℓ]
            by_cases hgm : GoodMask B T₀ L_freq m ζ j ℓ
            · simp [hgm]
            · simp only [hgm, not_false_eq_true, ↓reduceIte, norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg _) (hf _ _)
          · rw [if_neg hℓ, if_neg (fun h => h ⟨hstay, not_lt.mp hℓ⟩), norm_zero]
        have hsumm_r : Summable (fun ℓ : ℤ => if L_freq < ℓ.natAbs then ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖ else 0) :=
          Summable.of_nonneg_of_le (fun ℓ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
            (fun ℓ => by split_ifs <;> [exact le_rfl; exact norm_nonneg _]) hsumm_n
        have hsumm_l := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsumm_r
        rw [norm_mul]
        calc ‖prodG B j m ζ‖ * ‖∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
                Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                  f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖
            ≤ ‖prodG B j m ζ‖ * ∑' ℓ : ℤ, (if L_freq < ℓ.natAbs then
                ‖Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ‖ else 0) :=
              mul_le_mul_of_nonneg_left (le_trans (norm_tsum_le_tsum_norm hsumm_l)
                (Summable.tsum_le_tsum hpt hsumm_l hsumm_r)) (norm_nonneg _)
          _ ≤ ‖prodG B j m ζ‖ * ((1 / ((L_freq : ℝ) * (lamScale B (b j) j / (B : ℝ))) ^ 2) *
                wNorm (lamScale B (b j) j / (B : ℝ)) (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) :=
              mul_le_mul_of_nonneg_left htail (norm_nonneg _)
          _ ≤ ‖prodG B j m ζ‖ * (((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 *
                wNorm (lamScale B (b j) j / (B : ℝ)) (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) := by
              gcongr; exact wNorm_nonneg (by positivity) _
          _ = _ := by ring
      calc ‖∑ j ∈ S_stay, prodG B j m ζ * ∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖
          ≤ ∑ j ∈ S_stay, ‖prodG B j m ζ * ∑' ℓ : ℤ, if ¬ GoodMask B T₀ L_freq m ζ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
                f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ S_stay, ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 *
              (‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j))) :=
            Finset.sum_le_sum hterm_f
        _ = ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 *
              ∑ j ∈ S_stay, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 *
              ∑ j ∈ Finset.Ioc K₀ m, ‖prodG B j m ζ‖ * wNorm (lamScale B (b j) j / (B : ℝ))
                (Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j _ _ => mul_nonneg (norm_nonneg _)
                (wNorm_nonneg (by have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j).1 j; positivity) _))
        _ ≤ ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 * (1 / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_trans (sum_prodG_wNorm_le hB (fun k => (hb k).1) hm_lo hζ0 hζ_le) (op_contraction_const hB)
        _ ≤ ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2 := by nlinarith [sq_nonneg ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ))]
  · rw [norm_zero]; positivity

/-! ### 5. Neumann Series Truncation & Good-Path Extraction (Proposition 3.3) -/

/-- The bad-tail operator bound constant `ε_bad(B, s_max, T₀, L_freq)`. -/
noncomputable def epsBad (B s_max T₀ L_freq : ℕ) : ℝ :=
  20000 * (1 / (B : ℝ)) ^ (T₀ - 1) * (4 + Real.log (B : ℝ)) / (B : ℝ) +
    ((s_max : ℝ) * (B : ℝ) / (L_freq : ℝ)) ^ 2

lemma epsBad_nonneg {B : ℕ} (hB : 1 ≤ B) (s_max T₀ L_freq : ℕ) :
    0 ≤ epsBad B s_max T₀ L_freq := by
  unfold epsBad
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
  positivity

/-- `L_mask` depends only on the values of `f` on `InDom B K₀ K`. -/
lemma L_mask_congr_inDom {B : ℕ} (hB : 1 ≤ B) (b : ℕ → ℕ) (K₀ K : ℕ)
    (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    {f g : ℕ → ℤ → ℂ} (hfg : ∀ m ζ, InDom B K₀ K m ζ → f m ζ = g m ζ) (m : ℕ) (ζ : ℤ) :
    L_mask B b K₀ K mask f m ζ = L_mask B b K₀ K mask g m ζ := by
  unfold L_mask
  split_ifs with hcond
  · rcases hcond with ⟨hm_lo, hm_hi, _, _⟩
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine tsum_congr fun ℓ => ?_
    split_ifs
    · congr 1
      apply hfg
      have hj' := Finset.mem_Ioc.mp hj
      refine ⟨by omega, by omega, redMod_abs_le (Nat.one_le_pow _ _ (by omega)) _⟩
    · rfl
  · rfl

lemma L_mask_add {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    (f g : ℕ → ℤ → ℂ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ m ζ, ‖f m ζ‖ ≤ M) (hg : ∀ m ζ, ‖g m ζ‖ ≤ M)
    (m : ℕ) (ζ : ℤ) :
    L_mask B b K₀ K mask (fun m' ζ' => f m' ζ' + g m' ζ') m ζ =
      L_mask B b K₀ K mask f m ζ + L_mask B b K₀ K mask g m ζ := by
  unfold L_mask
  split_ifs with hcond
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]; congr 1
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
    have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
    have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ : ℝ) / (B : ℝ) ^ j)
    have hsumm_n := (summable_norm_of_wSummable (by positivity) hPsi.1).mul_right M
    have hsf : Summable (fun ℓ : ℤ => if mask m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
        split_ifs
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf _ _) (norm_nonneg _)
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hM) hsumm_n)
    have hsg : Summable (fun ℓ : ℤ => if mask m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          g (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => by
        split_ifs
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg _ _) (norm_nonneg _)
        · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hM) hsumm_n)
    rw [← hsf.tsum_add hsg]
    congr 1; funext ℓ; split_ifs <;> ring
  · ring

lemma L_mask_smul {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    (c : ℂ) (f : ℕ → ℤ → ℂ) (m : ℕ) (ζ : ℤ) :
    L_mask B b K₀ K mask (fun m' ζ' => c * f m' ζ') m ζ = c * L_mask B b K₀ K mask f m ζ := by
  unfold L_mask
  split_ifs with hcond
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpull : (∑' ℓ : ℤ, if mask m ζ j ℓ then
        Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
          (c * f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ)))) else 0) =
        c * ∑' ℓ : ℤ, if mask m ζ j ℓ then
          Psi_hat B (lamScale B (b j) j) ((ζ : ℝ) / (B : ℝ) ^ j) ℓ *
            f (j - 1) (redMod (B ^ (j - 1)) (ζ + ℓ * (Qscale B (b j) j : ℤ))) else 0 := by
      rw [← tsum_mul_left]
      congr 1; funext ℓ; split_ifs <;> ring
    rw [hpull]; ring
  · ring

lemma norm_L_bad_le_mul {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} {s_max : ℕ}
    (hb : ∀ k, 2 ≤ b k ∧ b k ≤ s_max) (K₀ K T₀ L_freq : ℕ) (hT₀ : 2 ≤ T₀) (hL : 1 ≤ L_freq)
    {M : ℝ} (hM : 0 ≤ M) {f : ℕ → ℤ → ℂ} (hf : ∀ m ζ, ‖f m ζ‖ ≤ M) (m : ℕ) (ζ : ℤ) :
    ‖L_bad B b K₀ K T₀ L_freq f m ζ‖ ≤ M * epsBad B s_max T₀ L_freq := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hf0 : f = fun _ _ => 0 := by
      funext m' ζ'; exact norm_le_zero_iff.mp (hf m' ζ')
    subst hf0
    have h0 : L_bad B b K₀ K T₀ L_freq (fun _ _ => 0) m ζ = 0 := by
      have := L_mask_smul hB (fun k => (hb k).1) K₀ K (fun m ζ j ℓ => ¬ GoodMask B T₀ L_freq m ζ j ℓ)
        0 (fun _ _ => 0) m ζ
      simpa [L_bad] using this
    rw [h0, norm_zero, zero_mul]
  · let g : ℕ → ℤ → ℂ := fun m' ζ' => ((M⁻¹ : ℝ) : ℂ) * f m' ζ'
    have hg : ∀ m' ζ', ‖g m' ζ'‖ ≤ 1 := by
      intro m' ζ'
      dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le)]
      calc M⁻¹ * ‖f m' ζ'‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hf m' ζ') (inv_nonneg.mpr hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    have hfg : f = fun m' ζ' => (M : ℂ) * g m' ζ' := by
      funext m' ζ'; dsimp [g]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hMpos.ne',
        Complex.ofReal_one, one_mul]
    have hsmul : L_bad B b K₀ K T₀ L_freq f m ζ = (M : ℂ) * L_bad B b K₀ K T₀ L_freq g m ζ := by
      conv_lhs => rw [hfg]
      unfold L_bad
      exact L_mask_smul hB (fun k => (hb k).1) K₀ K _ (M : ℂ) g m ζ
    rw [hsmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
    exact mul_le_mul_of_nonneg_left (norm_L_bad_le hB hb K₀ K T₀ L_freq hT₀ hL hg m ζ) hMpos.le

lemma norm_L_mask_iter_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (mask : ℕ → ℤ → ℕ → ℤ → Prop) [∀ m ζ j ℓ, Decidable (mask m ζ j ℓ)]
    {M : ℝ} (hM : 0 ≤ M) {f : ℕ → ℤ → ℂ} (hf : ∀ m ζ, ‖f m ζ‖ ≤ M) :
    ∀ s : ℕ, ∀ m ζ, ‖(L_mask B b K₀ K mask)^[s] f m ζ‖ ≤ (1 / 4 : ℝ) ^ s * M := by
  intro s
  induction s with
  | zero => intro m ζ; simp [hf m ζ]
  | succ s ih =>
    intro m ζ
    rw [Function.iterate_succ_apply']
    have hle := norm_L_mask_le hB hb K₀ K mask (by positivity) (fun m' ζ' _ => ih m' ζ') m ζ
    calc ‖L_mask B b K₀ K mask ((L_mask B b K₀ K mask)^[s] f) m ζ‖
        ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ s * M) := hle
      _ = (1 / 4 : ℝ) ^ (s + 1) * M := by ring

/-- Exact finite Neumann expansion of `Z` in terms of `L_op`. -/
lemma Zchar_neumann_exact {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K : ℕ) (a₀ : ℤ) :
    let x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
    let Z : ℕ → ℤ → ℂ := fun m ζ => Zchar B b K₀ x₀ (m - K₀) ζ
    let T : ℕ → ℤ → ℂ := Tterm B K₀ x₀
    ∀ J : ℕ, ∀ m ζ, InDom B K₀ K m ζ →
      Z m ζ = (∑ s ∈ Finset.range J, (L_op B b K₀ K)^[s] T m ζ) +
        (L_op B b K₀ K)^[J] Z m ζ := by
  dsimp only
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  set Z : ℕ → ℤ → ℂ := fun m ζ => Zchar B b K₀ x₀ (m - K₀) ζ
  set T : ℕ → ℤ → ℂ := Tterm B K₀ x₀
  have hZ1 : ∀ m ζ, ‖Z m ζ‖ ≤ 1 := fun m ζ => norm_Zchar_le_one (by omega) hb K₀ x₀ (m - K₀) ζ
  have hT1 : ∀ m ζ, ‖T m ζ‖ ≤ 1 := fun m ζ => norm_Tterm_le_one (by omega) K₀ x₀ m ζ
  have hstep : ∀ s : ℕ, ∀ m ζ, InDom B K₀ K m ζ →
      (L_op B b K₀ K)^[s] Z m ζ = (L_op B b K₀ K)^[s] T m ζ + (L_op B b K₀ K)^[s + 1] Z m ζ := by
    intro s
    induction s with
    | zero =>
      intro m ζ hdom
      simpa using Zchar_eq_T_add_L hB hb K₀ K a₀ m ζ hdom
    | succ s ih =>
      intro m ζ _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      change L_mask B b K₀ K (fun _ _ _ _ => True) ((L_op B b K₀ K)^[s] Z) m ζ =
        L_mask B b K₀ K (fun _ _ _ _ => True) ((L_op B b K₀ K)^[s] T) m ζ +
          L_mask B b K₀ K (fun _ _ _ _ => True) ((L_op B b K₀ K)^[s + 1] Z) m ζ
      rw [L_mask_congr_inDom (by omega) b K₀ K _ ih]
      have hbT : ∀ m' ζ', ‖(L_op B b K₀ K)^[s] T m' ζ'‖ ≤ 1 := fun m' ζ' =>
        le_trans (norm_L_mask_iter_le hB hb K₀ K (fun _ _ _ _ => True) zero_le_one hT1 s m' ζ')
          (by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num))
      have hbZ : ∀ m' ζ', ‖(L_op B b K₀ K)^[s + 1] Z m' ζ'‖ ≤ 1 := fun m' ζ' =>
        le_trans (norm_L_mask_iter_le hB hb K₀ K (fun _ _ _ _ => True) zero_le_one hZ1 (s + 1) m' ζ')
          (by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num))
      exact L_mask_add hB hb K₀ K _ _ _ zero_le_one hbT hbZ m ζ
  intro J
  induction J with
  | zero => intro m ζ _; simp [Z]
  | succ J ih =>
    intro m ζ hdom
    rw [ih m ζ hdom, Finset.sum_range_succ, hstep J m ζ hdom, add_assoc]

/-- Perturbation bound between `L_op^[s] T` and `L_good^[s] T`. -/
lemma norm_L_op_iter_sub_L_good_iter_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} {s_max : ℕ}
    (hb : ∀ k, 2 ≤ b k ∧ b k ≤ s_max) (K₀ K T₀ L_freq : ℕ) (hT₀ : 2 ≤ T₀) (hL : 1 ≤ L_freq)
    (x₀ : ℝ) :
    let T : ℕ → ℤ → ℂ := Tterm B K₀ x₀
    ∀ s : ℕ, ∀ m ζ,
      ‖(L_op B b K₀ K)^[s] T m ζ - (L_good B b K₀ K T₀ L_freq)^[s] T m ζ‖ ≤
        (s : ℝ) * (1 / 4 : ℝ) ^ (s - 1) * epsBad B s_max T₀ L_freq := by
  dsimp only
  set T : ℕ → ℤ → ℂ := Tterm B K₀ x₀
  have hT1 : ∀ m ζ, ‖T m ζ‖ ≤ 1 := fun m ζ => norm_Tterm_le_one (by omega) K₀ x₀ m ζ
  have heps_nn : 0 ≤ epsBad B s_max T₀ L_freq := epsBad_nonneg (by omega) s_max T₀ L_freq
  intro s
  induction s with
  | zero =>
    intro m ζ
    simp
  | succ s ih =>
    intro m ζ
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hb1 : ∀ m' ζ', ‖(L_op B b K₀ K)^[s] T m' ζ'‖ ≤ 1 := fun m' ζ' =>
      le_trans (norm_L_mask_iter_le hB (fun k => (hb k).1) K₀ K (fun _ _ _ _ => True) zero_le_one hT1 s m' ζ')
        (by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num))
    have hb2 : ∀ m' ζ', ‖(L_good B b K₀ K T₀ L_freq)^[s] T m' ζ'‖ ≤ 1 := fun m' ζ' =>
      le_trans (norm_L_mask_iter_le hB (fun k => (hb k).1) K₀ K (GoodMask B T₀ L_freq) zero_le_one hT1 s m' ζ')
        (by rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num))
    have hsplit := L_op_eq_add hB (fun k => (hb k).1) K₀ K T₀ L_freq _ hb1 m ζ
    have hsub := L_mask_sub hB (fun k => (hb k).1) K₀ K (GoodMask B T₀ L_freq) _ _ hb1 hb2 m ζ
    have hrew : L_op B b K₀ K ((L_op B b K₀ K)^[s] T) m ζ -
        L_good B b K₀ K T₀ L_freq ((L_good B b K₀ K T₀ L_freq)^[s] T) m ζ =
        L_good B b K₀ K T₀ L_freq (fun m' ζ' => (L_op B b K₀ K)^[s] T m' ζ' -
          (L_good B b K₀ K T₀ L_freq)^[s] T m' ζ') m ζ +
        L_bad B b K₀ K T₀ L_freq ((L_op B b K₀ K)^[s] T) m ζ := by
      rw [hsplit]; unfold L_good at *; rw [hsub]; ring
    rw [hrew]
    have h1 : ‖L_good B b K₀ K T₀ L_freq (fun m' ζ' => (L_op B b K₀ K)^[s] T m' ζ' -
        (L_good B b K₀ K T₀ L_freq)^[s] T m' ζ') m ζ‖ ≤
        (1 / 4 : ℝ) * ((s : ℝ) * (1 / 4 : ℝ) ^ (s - 1) * epsBad B s_max T₀ L_freq) :=
      norm_L_mask_le hB (fun k => (hb k).1) K₀ K (GoodMask B T₀ L_freq) (by positivity) (fun m' ζ' _ => ih m' ζ') m ζ
    have h2 : ‖L_bad B b K₀ K T₀ L_freq ((L_op B b K₀ K)^[s] T) m ζ‖ ≤
        (1 / 4 : ℝ) ^ s * epsBad B s_max T₀ L_freq := by
      have hbs : ∀ m' ζ', ‖(L_op B b K₀ K)^[s] T m' ζ'‖ ≤ (1 / 4 : ℝ) ^ s := fun m' ζ' => by
        change ‖(L_mask B b K₀ K (fun _ _ _ _ => True))^[s] T m' ζ'‖ ≤ (1 / 4 : ℝ) ^ s
        simpa using norm_L_mask_iter_le hB (fun k => (hb k).1) K₀ K (fun _ _ _ _ => True) zero_le_one hT1 s m' ζ'
      exact norm_L_bad_le_mul hB hb K₀ K T₀ L_freq hT₀ hL (by positivity) hbs m ζ
    have h1_simp : (1 / 4 : ℝ) * ((s : ℝ) * (1 / 4 : ℝ) ^ (s - 1) * epsBad B s_max T₀ L_freq) =
        (s : ℝ) * (1 / 4 : ℝ) ^ s * epsBad B s_max T₀ L_freq := by
      cases s with
      | zero => simp
      | succ s' => simp only [Nat.add_sub_cancel, pow_succ]; ring
    calc ‖L_good B b K₀ K T₀ L_freq (fun m' ζ' => (L_op B b K₀ K)^[s] T m' ζ' -
            (L_good B b K₀ K T₀ L_freq)^[s] T m' ζ') m ζ +
          L_bad B b K₀ K T₀ L_freq ((L_op B b K₀ K)^[s] T) m ζ‖
        ≤ ‖L_good B b K₀ K T₀ L_freq (fun m' ζ' => (L_op B b K₀ K)^[s] T m' ζ' -
            (L_good B b K₀ K T₀ L_freq)^[s] T m' ζ') m ζ‖ +
          ‖L_bad B b K₀ K T₀ L_freq ((L_op B b K₀ K)^[s] T) m ζ‖ := norm_add_le _ _
      _ ≤ (s : ℝ) * (1 / 4 : ℝ) ^ s * epsBad B s_max T₀ L_freq +
          (1 / 4 : ℝ) ^ s * epsBad B s_max T₀ L_freq := by linarith
      _ = ((s + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (s + 1 - 1) * epsBad B s_max T₀ L_freq := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

lemma sum_mul_quarter_pow_le (J : ℕ) :
    ∑ s ∈ Finset.range J, (s : ℝ) * (1 / 4 : ℝ) ^ (s - 1) ≤ 2 := by
  have haux : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ k =
      16 / 9 - (16 / 9 + (4 / 3) * (n : ℝ)) * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast; ring
  cases J with
  | zero => norm_num
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    rw [haux n]
    have hnn : 0 ≤ (16 / 9 + (4 / 3) * (n : ℝ)) * (1 / 4 : ℝ) ^ n := by positivity
    linarith

/-- Truncated Neumann approximation error for `Zchar` via `L_good`. -/
lemma norm_Zchar_sub_L_good_sum_le {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} {s_max : ℕ}
    (hb : ∀ k, 2 ≤ b k ∧ b k ≤ s_max) (K₀ K T₀ L_freq J : ℕ) (hT₀ : 2 ≤ T₀) (hL : 1 ≤ L_freq)
    (a₀ : ℤ) {m : ℕ} {ζ : ℤ} (hdom : InDom B K₀ K m ζ) :
    let x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
    ‖Zchar B b K₀ x₀ (m - K₀) ζ -
      ∑ s ∈ Finset.range J, (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) m ζ‖ ≤
      (1 / 4 : ℝ) ^ J + 2 * epsBad B s_max T₀ L_freq := by
  dsimp only
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  set Z : ℕ → ℤ → ℂ := fun m' ζ' => Zchar B b K₀ x₀ (m' - K₀) ζ'
  set T : ℕ → ℤ → ℂ := Tterm B K₀ x₀
  have hZ1 : ∀ m' ζ', ‖Z m' ζ'‖ ≤ 1 := fun m' ζ' => norm_Zchar_le_one (by omega) (fun k => (hb k).1) K₀ x₀ (m' - K₀) ζ'
  have hex : Z m ζ = (∑ s ∈ Finset.range J, (L_op B b K₀ K)^[s] T m ζ) + (L_op B b K₀ K)^[J] Z m ζ :=
    Zchar_neumann_exact hB (fun k => (hb k).1) K₀ K a₀ J m ζ hdom
  have hrew : Z m ζ - ∑ s ∈ Finset.range J, (L_good B b K₀ K T₀ L_freq)^[s] T m ζ =
      (L_op B b K₀ K)^[J] Z m ζ +
        ∑ s ∈ Finset.range J, ((L_op B b K₀ K)^[s] T m ζ - (L_good B b K₀ K T₀ L_freq)^[s] T m ζ) := by
    rw [hex, Finset.sum_sub_distrib]; ring
  rw [hrew]
  have h1 : ‖(L_op B b K₀ K)^[J] Z m ζ‖ ≤ (1 / 4 : ℝ) ^ J := by
    change ‖(L_mask B b K₀ K (fun _ _ _ _ => True))^[J] Z m ζ‖ ≤ (1 / 4 : ℝ) ^ J
    simpa using norm_L_mask_iter_le hB (fun k => (hb k).1) K₀ K (fun _ _ _ _ => True) zero_le_one hZ1 J m ζ
  have h2 : ‖∑ s ∈ Finset.range J, ((L_op B b K₀ K)^[s] T m ζ -
      (L_good B b K₀ K T₀ L_freq)^[s] T m ζ)‖ ≤ 2 * epsBad B s_max T₀ L_freq := by
    calc ‖∑ s ∈ Finset.range J, ((L_op B b K₀ K)^[s] T m ζ -
            (L_good B b K₀ K T₀ L_freq)^[s] T m ζ)‖
        ≤ ∑ s ∈ Finset.range J, ‖(L_op B b K₀ K)^[s] T m ζ -
            (L_good B b K₀ K T₀ L_freq)^[s] T m ζ‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range J, (s : ℝ) * (1 / 4 : ℝ) ^ (s - 1) * epsBad B s_max T₀ L_freq :=
          Finset.sum_le_sum fun s _ => norm_L_op_iter_sub_L_good_iter_le hB hb K₀ K T₀ L_freq hT₀ hL x₀ s m ζ
      _ = (∑ s ∈ Finset.range J, (s : ℝ) * (1 / 4 : ℝ) ^ (s - 1)) * epsBad B s_max T₀ L_freq :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * epsBad B s_max T₀ L_freq :=
          mul_le_mul_of_nonneg_right (sum_mul_quarter_pow_le J) (epsBad_nonneg (by omega) s_max T₀ L_freq)
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-- A length-`s` good frequency-transition path in the truncated Neumann expansion. -/
structure GoodPath (B : ℕ) (b : ℕ → ℕ) (K₀ K T₀ L_freq s : ℕ) (m₀ : ℕ) (ζ₀ : ℤ) where
  m : Fin (s + 1) → ℕ
  ζ : Fin (s + 1) → ℤ
  j : Fin s → ℕ
  ℓ : Fin s → ℤ
  start_m : m 0 = m₀
  start_ζ : ζ 0 = ζ₀
  inDom_step : ∀ i : Fin s,
    K₀ < m i.castSucc ∧ m i.castSucc ≤ K ∧ ζ i.castSucc ≠ 0 ∧ 2 * |ζ i.castSucc| ≤ (B ^ m i.castSucc : ℤ)
  j_mem : ∀ i : Fin s, K₀ < j i ∧ j i ≤ m i.castSucc
  good_step : ∀ i : Fin s, GoodMask B T₀ L_freq (m i.castSucc) (ζ i.castSucc) (j i) (ℓ i)
  next_m : ∀ i : Fin s, m i.succ = j i - 1
  next_ζ : ∀ i : Fin s, ζ i.succ = redMod (B ^ (j i - 1)) (ζ i.castSucc + ℓ i * (Qscale B (b (j i)) (j i) : ℤ))

/-- Prepend one valid good transition step to a length-`s` good path. -/
def GoodPath.cons {B : ℕ} {b : ℕ → ℕ} {K₀ K T₀ L_freq s m₀ j₀ : ℕ} {ζ₀ ℓ₀ : ℤ}
    (hdom : K₀ < m₀ ∧ m₀ ≤ K ∧ ζ₀ ≠ 0 ∧ 2 * |ζ₀| ≤ (B ^ m₀ : ℤ))
    (hj : K₀ < j₀ ∧ j₀ ≤ m₀) (hgood : GoodMask B T₀ L_freq m₀ ζ₀ j₀ ℓ₀)
    (P : GoodPath B b K₀ K T₀ L_freq s (j₀ - 1) (redMod (B ^ (j₀ - 1)) (ζ₀ + ℓ₀ * (Qscale B (b j₀) j₀ : ℤ)))) :
    GoodPath B b K₀ K T₀ L_freq (s + 1) m₀ ζ₀ where
  m := Fin.cons m₀ P.m
  ζ := Fin.cons ζ₀ P.ζ
  j := Fin.cons j₀ P.j
  ℓ := Fin.cons ℓ₀ P.ℓ
  start_m := rfl
  start_ζ := rfl
  inDom_step := fun i => Fin.cases hdom (fun i' => by simpa using P.inDom_step i') i
  j_mem := fun i => Fin.cases hj (fun i' => by simpa using P.j_mem i') i
  good_step := fun i => Fin.cases hgood (fun i' => by simpa using P.good_step i') i
  next_m := fun i => Fin.cases (by simpa using P.start_m) (fun i' => by simpa using P.next_m i') i
  next_ζ := fun i => Fin.cases (by simpa using P.start_ζ) (fun i' => by simpa using P.next_ζ i') i

/-- If every length-`s` good path from `(m₀, ζ₀)` terminates with `‖Tterm‖ ≤ θ`, then
`‖(L_good^[s] Tterm) m₀ ζ₀‖ ≤ (1 / 4) ^ s * θ`. -/
lemma norm_L_good_iter_le_of_avoids {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    (K₀ K T₀ L_freq : ℕ) (x₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ s : ℕ, ∀ m₀ ζ₀,
      (∀ P : GoodPath B b K₀ K T₀ L_freq s m₀ ζ₀,
        ‖Tterm B K₀ x₀ (P.m (Fin.last s)) (P.ζ (Fin.last s))‖ ≤ θ) →
      ‖(L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) m₀ ζ₀‖ ≤ (1 / 4 : ℝ) ^ s * θ := by
  intro s
  induction s with
  | zero =>
    intro m₀ ζ₀ hP
    let P₀ : GoodPath B b K₀ K T₀ L_freq 0 m₀ ζ₀ :=
      { m := fun _ => m₀, ζ := fun _ => ζ₀, j := Fin.elim0, ℓ := Fin.elim0,
        start_m := rfl, start_ζ := rfl,
        inDom_step := fun i => Fin.elim0 i, j_mem := fun i => Fin.elim0 i, good_step := fun i => Fin.elim0 i,
        next_m := fun i => Fin.elim0 i, next_ζ := fun i => Fin.elim0 i }
    simpa [P₀] using hP P₀
  | succ s ih =>
    intro m₀ ζ₀ hP
    rw [Function.iterate_succ_apply']
    unfold L_good L_mask
    split_ifs with hcond
    · rcases hcond with ⟨hm_lo, hm_hi, hζ0, hζ_le⟩
      have hterm : ∀ j ∈ Finset.Ioc K₀ m₀,
          ‖prodG B j m₀ ζ₀ * ∑' ℓ : ℤ,
            if GoodMask B T₀ L_freq m₀ ζ₀ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ *
                (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) (j - 1)
                  (redMod (B ^ (j - 1)) (ζ₀ + ℓ * (Qscale B (b j) j : ℤ)))
            else 0‖ ≤
          (‖prodG B j m₀ ζ₀‖ * wNorm (lamScale B (b j) j / (B : ℝ))
            (Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j))) * ((1 / 4 : ℝ) ^ s * θ) := by
        intro j hj
        have hj' := Finset.mem_Ioc.mp hj
        have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb j) j
        have hlam0 := lamScale_pos (by omega : 1 ≤ B) (hb j) j
        have hPsi := psi_hat_master hB hlam0 hlam.2 ((ζ₀ : ℝ) / (B : ℝ) ^ j)
        have hsumm_n := summable_norm_of_wSummable (by positivity) hPsi.1
        have hpt : ∀ ℓ : ℤ, ‖if GoodMask B T₀ L_freq m₀ ζ₀ j ℓ then
              Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ *
                (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) (j - 1)
                  (redMod (B ^ (j - 1)) (ζ₀ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ ≤
            ‖Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ‖ * ((1 / 4 : ℝ) ^ s * θ) := by
          intro ℓ
          by_cases hg : GoodMask B T₀ L_freq m₀ ζ₀ j ℓ
          · rw [if_pos hg, norm_mul]
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply ih
            intro P'
            have hcons := hP (GoodPath.cons ⟨hm_lo, hm_hi, hζ0, hζ_le⟩ hj' hg P')
            have hlast : Fin.last (s + 1) = (Fin.last s).succ := rfl
            rw [hlast] at hcons
            simpa [GoodPath.cons] using hcons
          · rw [if_neg hg, norm_zero]; positivity
        have hsumm_r := hsumm_n.mul_right ((1 / 4 : ℝ) ^ s * θ)
        have hsumm_l := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsumm_r
        rw [norm_mul, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc ‖∑' ℓ : ℤ, if GoodMask B T₀ L_freq m₀ ζ₀ j ℓ then
                Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ *
                  (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) (j - 1)
                    (redMod (B ^ (j - 1)) (ζ₀ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖
            ≤ ∑' ℓ : ℤ, ‖if GoodMask B T₀ L_freq m₀ ζ₀ j ℓ then
                Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ *
                  (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) (j - 1)
                    (redMod (B ^ (j - 1)) (ζ₀ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ :=
              norm_tsum_le_tsum_norm hsumm_l
          _ ≤ ∑' ℓ : ℤ, ‖Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ‖ *
                ((1 / 4 : ℝ) ^ s * θ) := Summable.tsum_le_tsum hpt hsumm_l hsumm_r
          _ = (∑' ℓ : ℤ, ‖Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ‖) *
                ((1 / 4 : ℝ) ^ s * θ) := tsum_mul_right
          _ ≤ wNorm (lamScale B (b j) j / (B : ℝ))
                (Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j)) *
                ((1 / 4 : ℝ) ^ s * θ) :=
              mul_le_mul_of_nonneg_right (tsum_norm_le_wNorm (by positivity) hPsi.1) (by positivity)
      calc ‖∑ j ∈ Finset.Ioc K₀ m₀, prodG B j m₀ ζ₀ * ∑' ℓ : ℤ,
              if GoodMask B T₀ L_freq m₀ ζ₀ j ℓ then
                Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ *
                  (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) (j - 1)
                    (redMod (B ^ (j - 1)) (ζ₀ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖
          ≤ ∑ j ∈ Finset.Ioc K₀ m₀, ‖prodG B j m₀ ζ₀ * ∑' ℓ : ℤ,
              if GoodMask B T₀ L_freq m₀ ζ₀ j ℓ then
                Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j) ℓ *
                  (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) (j - 1)
                    (redMod (B ^ (j - 1)) (ζ₀ + ℓ * (Qscale B (b j) j : ℤ))) else 0‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ioc K₀ m₀, (‖prodG B j m₀ ζ₀‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j))) * ((1 / 4 : ℝ) ^ s * θ) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.Ioc K₀ m₀, ‖prodG B j m₀ ζ₀‖ * wNorm (lamScale B (b j) j / (B : ℝ))
              (Psi_hat B (lamScale B (b j) j) ((ζ₀ : ℝ) / (B : ℝ) ^ j))) * ((1 / 4 : ℝ) ^ s * θ) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ s * θ) :=
            mul_le_mul_of_nonneg_right
              (le_trans (sum_prodG_wNorm_le hB hb hm_lo hζ0 hζ_le) (op_contraction_const hB)) (by positivity)
        _ = (1 / 4 : ℝ) ^ (s + 1) * θ := by ring
    · rw [norm_zero]; positivity

/-- Proposition 3.3: If `‖Zchar(K - K₀, ζ₀)‖ ≥ δ / 4` (with `J, T₀, L_freq` making truncation and bad
tails `≤ δ / 16`), then there exists a length-`s < J` good path starting at `(K, ζ₀)` whose terminal
frequency satisfies `|ζ_s| < (8 / δ) * B^{K₀}`. -/
theorem exists_good_path_of_large_Zchar {B : ℕ} (hB : 10 ^ 7 ≤ B) {b : ℕ → ℕ} {s_max : ℕ}
    (hb : ∀ k, 2 ≤ b k ∧ b k ≤ s_max) (K₀ K T₀ L_freq J : ℕ) (hT₀ : 2 ≤ T₀) (hL : 1 ≤ L_freq)
    (a₀ : ℤ) {ζ₀ : ℤ} (hdom : InDom B K₀ K K ζ₀) {δ : ℝ} (hδ : 0 < δ)
    (hJ : (1 / 4 : ℝ) ^ J ≤ δ / 16) (heps : 2 * epsBad B s_max T₀ L_freq ≤ δ / 16)
    (hlarge : δ / 4 ≤ ‖Zchar B b K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) (K - K₀) ζ₀‖) :
    ∃ s < J, ∃ P : GoodPath B b K₀ K T₀ L_freq s K ζ₀,
      |(P.ζ (Fin.last s) : ℝ)| < (8 / δ) * (B : ℝ) ^ K₀ := by
  set x₀ : ℝ := (a₀ : ℝ) / (B : ℝ) ^ K₀
  have htrunc := norm_Zchar_sub_L_good_sum_le hB hb K₀ K T₀ L_freq J hT₀ hL a₀ hdom
  have hsum_ge : δ / 8 ≤ ‖∑ s ∈ Finset.range J, (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) K ζ₀‖ := by
    have htri := norm_sub_norm_le (Zchar B b K₀ x₀ (K - K₀) ζ₀)
      (∑ s ∈ Finset.range J, (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) K ζ₀)
    linarith
  by_contra hnone
  push Not at hnone
  have havoid : ∀ s < J, ∀ P : GoodPath B b K₀ K T₀ L_freq s K ζ₀,
      ‖Tterm B K₀ x₀ (P.m (Fin.last s)) (P.ζ (Fin.last s))‖ ≤ δ / 16 := by
    intro s hs P
    have hge := hnone s hs P
    have hζs_ne : P.ζ (Fin.last s) ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero, abs_zero] at hge
      have : (0 : ℝ) < (8 / δ) * (B : ℝ) ^ K₀ := by positivity
      linarith
    have hm_ge : K₀ ≤ P.m (Fin.last s) := by
      cases s with
      | zero => simpa [P.start_m] using hdom.1
      | succ s' =>
        have hlast : Fin.last (s' + 1) = (Fin.last s').succ := rfl
        rw [hlast, P.next_m]
        have := (P.j_mem (Fin.last s')).1; omega
    have hζs_le : 2 * |P.ζ (Fin.last s)| ≤ (B ^ P.m (Fin.last s) : ℤ) := by
      cases s with
      | zero => simpa [P.start_m, P.start_ζ] using hdom.2.2
      | succ s' =>
        have hlast : Fin.last (s' + 1) = (Fin.last s').succ := rfl
        rw [hlast, P.next_m, P.next_ζ]
        exact redMod_abs_le (Nat.one_le_pow _ _ (by omega)) _
    have hT := norm_Tterm_le_div (by omega : 2 ≤ B) x₀ hm_ge hζs_ne hζs_le
    have hpos : (0 : ℝ) < 2 * |(P.ζ (Fin.last s) : ℝ)| := by
      have : (0 : ℝ) < |(P.ζ (Fin.last s) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hζs_ne)
      linarith
    refine le_trans hT ?_
    rw [div_le_iff₀ hpos]
    have hmul : (8 / δ) * (B : ℝ) ^ K₀ * (δ / 8) = (B : ℝ) ^ K₀ := by field_simp [hδ.ne']
    nlinarith
  have hsum_le : ‖∑ s ∈ Finset.range J, (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) K ζ₀‖ ≤
      (4 / 3 : ℝ) * (δ / 16) := by
    calc ‖∑ s ∈ Finset.range J, (L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) K ζ₀‖
        ≤ ∑ s ∈ Finset.range J, ‖(L_good B b K₀ K T₀ L_freq)^[s] (Tterm B K₀ x₀) K ζ₀‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range J, (1 / 4 : ℝ) ^ s * (δ / 16) :=
          Finset.sum_le_sum fun s hs =>
            norm_L_good_iter_le_of_avoids hB (fun k => (hb k).1) K₀ K T₀ L_freq x₀ (by positivity)
              s K ζ₀ (havoid s (Finset.mem_range.mp hs))
      _ = (∑ s ∈ Finset.range J, (1 / 4 : ℝ) ^ s) * (δ / 16) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 / 3 : ℝ) * (δ / 16) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
          linarith [show ((1 / 4 : ℝ) ^ J - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4) ^ J) by ring]
  linarith

/-- Unroll a `GoodPath` into an explicit linear relation over `ℤ` with bounded wrap-around integers `M i`. -/
lemma GoodPath.unroll {B : ℕ} (hB : 2 ≤ B) {b : ℕ → ℕ} (hb : ∀ k, 2 ≤ b k)
    {K₀ K T₀ L_freq s m₀ : ℕ} {ζ₀ : ℤ} (P : GoodPath B b K₀ K T₀ L_freq s m₀ ζ₀) :
    ∃ M : Fin s → ℤ,
      (∀ i : Fin s, (M i).natAbs ≤ B ^ (T₀ + 1) + L_freq + 1) ∧
      (∀ i : Fin s, P.j i ≤ m₀) ∧
      P.ζ (Fin.last s) =
        ζ₀ + ∑ i : Fin s, (P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) + M i * (B ^ (P.j i - 1) : ℤ)) := by
  have hm_le : ∀ k : Fin (s + 1), P.m k ≤ m₀ := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact le_of_eq P.start_m
    | succ k ih =>
      have hk' : k < s := by omega
      have h1 : P.m ⟨k + 1, hk⟩ = P.j ⟨k, hk'⟩ - 1 := P.next_m ⟨k, hk'⟩
      have h2 : P.j ⟨k, hk'⟩ ≤ P.m ⟨k, by omega⟩ := (P.j_mem ⟨k, hk'⟩).2
      have h3 : P.m ⟨k, by omega⟩ ≤ m₀ := ih (by omega)
      omega
  have hj_le : ∀ i : Fin s, P.j i ≤ m₀ := fun i => le_trans (P.j_mem i).2 (hm_le i.castSucc)
  have hex_M : ∀ i : Fin s, ∃ Mi : ℤ,
      Mi.natAbs ≤ B ^ (T₀ + 1) + L_freq + 1 ∧
      P.ζ i.succ = P.ζ i.castSucc + P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) + Mi * (B ^ (P.j i - 1) : ℤ) := by
    intro i
    have hN : 1 ≤ B ^ (P.j i - 1) := Nat.one_le_pow _ _ (by omega)
    obtain ⟨q, hq⟩ := redMod_eq_add_mul (B ^ (P.j i - 1)) (P.ζ i.castSucc + P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ))
    refine ⟨q, ?_, ?_⟩
    · have hN_pos : (0 : ℝ) < (B : ℝ) ^ (P.j i - 1) := by positivity
      have hq_eq : ((q : ℤ) : ℝ) * (B : ℝ) ^ (P.j i - 1) =
          (P.ζ i.succ : ℝ) - (P.ζ i.castSucc : ℝ) - (P.ℓ i : ℝ) * (Qscale B (b (P.j i)) (P.j i) : ℝ) := by
        have h1 : P.ζ i.succ = P.ζ i.castSucc + P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) + q * (B ^ (P.j i - 1) : ℤ) := by
          rw [P.next_ζ, hq]; push_cast; rfl
        have h1R : (P.ζ i.succ : ℝ) = (P.ζ i.castSucc : ℝ) +
            (P.ℓ i : ℝ) * (Qscale B (b (P.j i)) (P.j i) : ℝ) + ((q : ℤ) : ℝ) * (B : ℝ) ^ (P.j i - 1) := by
          exact_mod_cast h1
        linarith
      have habs_succ : |(P.ζ i.succ : ℝ)| ≤ (B : ℝ) ^ (P.j i - 1) := by
        have h1 := redMod_abs_le hN (P.ζ i.castSucc + P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ))
        rw [← P.next_ζ] at h1
        have h1R : 2 * |(P.ζ i.succ : ℝ)| ≤ (B : ℝ) ^ (P.j i - 1) := by exact_mod_cast h1
        linarith
      have habs_curr : |(P.ζ i.castSucc : ℝ)| ≤ (B : ℝ) ^ (T₀ + 1) * (B : ℝ) ^ (P.j i - 1) := by
        have hκ := kappaScale_bounds hB (P.inDom_step i).2.2.1
        have hgood := (P.good_step i).1
        have hj_pos : 1 ≤ P.j i := by have := (P.j_mem i).1; omega
        have hκ_le : kappaScale B (P.ζ i.castSucc) ≤ (T₀ + 1) + (P.j i - 1) := by omega
        have hpow_le : (B : ℝ) ^ kappaScale B (P.ζ i.castSucc) ≤ (B : ℝ) ^ ((T₀ + 1) + (P.j i - 1)) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ B)) hκ_le
        rw [pow_add] at hpow_le
        linarith [hκ.2, abs_nonneg (P.ζ i.castSucc : ℝ)]
      have habs_Q : |(P.ℓ i : ℝ) * (Qscale B (b (P.j i)) (P.j i) : ℝ)| ≤ (L_freq : ℝ) * (B : ℝ) ^ (P.j i - 1) := by
        rw [abs_mul, Nat.abs_cast]
        have hℓ : |(P.ℓ i : ℝ)| ≤ (L_freq : ℝ) := by
          have := (P.good_step i).2
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast this
        have hQ : (Qscale B (b (P.j i)) (P.j i) : ℝ) ≤ (B : ℝ) ^ (P.j i - 1) := by
          exact_mod_cast Qscale_le B (b (P.j i)) (P.j i) (by omega)
        exact mul_le_mul hℓ hQ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have htot : |((q : ℤ) : ℝ)| * (B : ℝ) ^ (P.j i - 1) ≤
          ((B : ℝ) ^ (T₀ + 1) + (L_freq : ℝ) + 1) * (B : ℝ) ^ (P.j i - 1) := by
        have hrew : |((q : ℤ) : ℝ)| * (B : ℝ) ^ (P.j i - 1) =
            |((q : ℤ) : ℝ) * (B : ℝ) ^ (P.j i - 1)| := by
          rw [abs_mul, abs_of_pos hN_pos]
        rw [hrew, hq_eq]
        have htri := abs_sub ((P.ζ i.succ : ℝ) - (P.ζ i.castSucc : ℝ)) ((P.ℓ i : ℝ) * (Qscale B (b (P.j i)) (P.j i) : ℝ))
        have htri2 := abs_sub (P.ζ i.succ : ℝ) (P.ζ i.castSucc : ℝ)
        linarith
      have hbdR : |((q : ℤ) : ℝ)| ≤ (B : ℝ) ^ (T₀ + 1) + (L_freq : ℝ) + 1 :=
        le_of_mul_le_mul_right htot hN_pos
      have hbdNat : ((q.natAbs : ℕ) : ℝ) ≤ ((B ^ (T₀ + 1) + L_freq + 1 : ℕ) : ℝ) := by
        have habs_eq : |((q : ℤ) : ℝ)| = ((q.natAbs : ℕ) : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [← habs_eq]; push_cast; exact hbdR
      exact_mod_cast hbdNat
    · rw [P.next_ζ, hq]; push_cast; rfl
  choose M hM_bd hM_eq using hex_M
  refine ⟨M, hM_bd, hj_le, ?_⟩
  have htel : ∀ k : ℕ, (hk : k ≤ s) →
      P.ζ ⟨k, by omega⟩ = ζ₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < k),
        (P.ℓ i * (Qscale B (b (P.j i)) (P.j i) : ℤ) + M i * (B ^ (P.j i - 1) : ℤ)) := by
    intro k hk
    induction k with
    | zero =>
      have : (Finset.univ.filter (fun i : Fin s => i.1 < 0)) = ∅ := by
        ext i; simp
      rw [this, Finset.sum_empty, add_zero]; exact P.start_ζ
    | succ k ih =>
      have hk' : k < s := by omega
      let ik : Fin s := ⟨k, hk'⟩
      have hfilt : Finset.univ.filter (fun i : Fin s => i.1 < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin s => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ik, Fin.ext_iff]
        omega
      have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin s => i.1 < k) := by
        simp [ik]
      rw [hfilt, Finset.sum_insert hnotmem]
      have hstep := hM_eq ik
      have hprev := ih (by omega)
      change P.ζ ik.succ = _
      rw [hstep]
      change (P.ζ ⟨k, by omega⟩ + _) + _ = _
      rw [hprev]; ring
  have hlast := htel s le_rfl
  have hall : Finset.univ.filter (fun i : Fin s => i.1 < s) = Finset.univ := by
    ext i; simp [i.2]
  rw [hall] at hlast
  exact hlast

end BecherBugeaud261209007
