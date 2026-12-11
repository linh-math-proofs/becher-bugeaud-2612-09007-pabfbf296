module

public import Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace BecherBugeaud261209007

open Filter Topology
open scoped BigOperators

/-! ### 1. Digit, complexity, and exponential basics -/

lemma digit_lt (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (k : ℕ) : digit b ξ k < b := by
  unfold digit
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlt : (b : ℝ) * Int.fract ((b : ℝ) ^ k * ξ) < (b : ℝ) := by
    calc (b : ℝ) * Int.fract ((b : ℝ) ^ k * ξ) < (b : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hb_pos
      _ = (b : ℝ) := mul_one _
  exact (Nat.floor_lt (mul_nonneg hb_pos.le (Int.fract_nonneg _))).2 hlt

lemma fract_step (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (k : ℕ) :
    Int.fract ((b : ℝ) ^ k * ξ) =
      (digit b ξ k : ℝ) / (b : ℝ) + Int.fract ((b : ℝ) ^ (k + 1) * ξ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  set y : ℝ := (b : ℝ) ^ k * ξ
  have hy_next : (b : ℝ) ^ (k + 1) * ξ = ((b : ℤ) * ⌊y⌋ : ℤ) + (b : ℝ) * Int.fract y := by
    have hsplit : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    calc (b : ℝ) ^ (k + 1) * ξ = (b : ℝ) * y := by rw [pow_succ', mul_assoc]
      _ = (b : ℝ) * ((⌊y⌋ : ℝ) + Int.fract y) := by rw [← hsplit]
      _ = ((b : ℤ) * ⌊y⌋ : ℤ) + (b : ℝ) * Int.fract y := by push_cast; ring
  have hfract_next : Int.fract ((b : ℝ) ^ (k + 1) * ξ) = Int.fract ((b : ℝ) * Int.fract y) := by
    rw [hy_next, Int.fract_intCast_add]
  have hnonneg : 0 ≤ (b : ℝ) * Int.fract y := mul_nonneg hb_pos.le (Int.fract_nonneg _)
  have hfloor_eq : (digit b ξ k : ℝ) = (⌊(b : ℝ) * Int.fract y⌋ : ℝ) := by
    change ((⌊(b : ℝ) * Int.fract y⌋₊ : ℕ) : ℝ) = (⌊(b : ℝ) * Int.fract y⌋ : ℝ)
    rw [← Int.cast_natCast, Int.natCast_floor_eq_floor hnonneg]
  have hmul : (b : ℝ) * Int.fract y = (digit b ξ k : ℝ) + Int.fract ((b : ℝ) ^ (k + 1) * ξ) := by
    rw [hfract_next, hfloor_eq, Int.floor_add_fract]
  field_simp [hb_ne]
  linarith

lemma fract_partial_sum (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (N : ℕ) :
    ∀ t : ℕ,
      Int.fract ((b : ℝ) ^ N * ξ) =
        (∑ j ∈ Finset.range t, (digit b ξ (N + j) : ℝ) / (b : ℝ) ^ (j + 1)) +
          Int.fract ((b : ℝ) ^ (N + t) * ξ) / (b : ℝ) ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := fract_step b hb ξ (N + t)
    have hpow : (b : ℝ) ^ (N + (t + 1)) * ξ = (b : ℝ) ^ (N + t + 1) * ξ := by rw [Nat.add_assoc]
    rw [hpow, hstep]
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hb_ne]
    ring

private def boundedBlocks' (b n : ℕ) : Set (Fin n → ℕ) :=
  {w : Fin n → ℕ | ∀ i : Fin n, w i < b}

private lemma boundedBlocks'_finite (b n : ℕ) : (boundedBlocks' b n).Finite := by
  have heq : boundedBlocks' b n = Set.range (fun f : Fin n → Fin b => fun i : Fin n => (f i).1) := by
    ext w
    simp only [boundedBlocks', Set.mem_setOf_eq, Set.mem_range]
    exact ⟨fun hw => ⟨fun i => ⟨w i, hw i⟩, rfl⟩, fun ⟨f, hf⟩ i => hf ▸ (f i).2⟩
  rw [heq]
  exact Set.finite_range _

lemma blocks_finite (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (n : ℕ) : (blocks b ξ n).Finite :=
  (boundedBlocks'_finite b n).subset (by rintro w ⟨j, rfl⟩ i; exact digit_lt b hb ξ (j + i.1))

lemma complexity_pos (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (n : ℕ) : 1 ≤ complexity b ξ n := by
  unfold complexity
  have hne : (blocks b ξ n).Nonempty := ⟨fun i => digit b ξ (0 + i.1), ⟨0, rfl⟩⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos (blocks_finite b hb ξ n)).2 hne)

lemma complexity_submult (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (n m : ℕ) :
    complexity b ξ (n + m) ≤ complexity b ξ n * complexity b ξ m := by
  unfold complexity
  let split : (Fin (n + m) → ℕ) → (Fin n → ℕ) × (Fin m → ℕ) :=
    fun w => (fun i => w (Fin.castAdd m i), fun j => w (Fin.natAdd n j))
  have hsplit_inj : Function.Injective split := by
    intro w₁ w₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext k
    by_cases hk : k.1 < n
    · have hcast : Fin.castAdd m ⟨k.1, hk⟩ = k := Fin.ext rfl
      rw [← hcast]; exact congrFun h1 ⟨k.1, hk⟩
    · have hk' : k.1 - n < m := by omega
      have hnat : Fin.natAdd n ⟨k.1 - n, hk'⟩ = k := Fin.ext (by dsimp; omega)
      rw [← hnat]; exact congrFun h2 ⟨k.1 - n, hk'⟩
  have himg : split '' blocks b ξ (n + m) ⊆ blocks b ξ n ×ˢ blocks b ξ m := by
    rintro _ ⟨w, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨j, funext fun _ => rfl⟩, ⟨j + n, funext fun i => by dsimp [split]; rw [Nat.add_assoc]⟩⟩
  have hfin_prod := (blocks_finite b hb ξ n).prod (blocks_finite b hb ξ m)
  calc (blocks b ξ (n + m)).ncard
      = (split '' blocks b ξ (n + m)).ncard := (Set.ncard_image_of_injective _ hsplit_inj).symm
    _ ≤ (blocks b ξ n ×ˢ blocks b ξ m).ncard := Set.ncard_le_ncard himg hfin_prod
    _ = (blocks b ξ n).ncard * (blocks b ξ m).ncard := Set.ncard_prod

/-- The additive character `e(t) = exp(2πi t)`. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  change starRingEnd ℂ _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : 2 * ↑Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * ↑Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_e_sub_one_eq (t : ℝ) : ‖e t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have h1 : e t - 1 = e (t / 2) * (e (t / 2) - e (-(t / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have ha : t / 2 + t / 2 = t := by ring
    have hb : t / 2 + -(t / 2) = 0 := by ring
    rw [ha, hb, e_zero]
  rw [h1, norm_mul, norm_e, one_mul]
  have h2 : e (t / 2) - e (-(t / 2)) = 2 * Complex.I * Real.sin (Real.pi * t) := by
    unfold e
    have ha : 2 * ↑Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) = ↑(Real.pi * t) * Complex.I := by
      push_cast; ring
    have hb : 2 * ↑Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ↑(-(Real.pi * t)) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add]; ring_nf
  rw [h1, norm_mul, norm_e, one_mul, norm_e_sub_one_eq]
  calc 2 * |Real.sin (Real.pi * (x - y))|
      ≤ 2 * |Real.pi * (x - y)| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_pos Real.pi_pos]; ring

/-- Distance to the nearest integer `‖t‖_𝕋 = min({t}, 1 - {t})`. -/
noncomputable def distT (t : ℝ) : ℝ :=
  min (Int.fract t) (1 - Int.fract t)

lemma distT_nonneg (t : ℝ) : 0 ≤ distT t :=
  le_min (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

lemma distT_le_half (t : ℝ) : distT t ≤ 1 / 2 := by
  unfold distT
  by_cases h : Int.fract t ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma distT_add_int (t : ℝ) (k : ℤ) : distT (t + k) = distT t := by
  simp [distT, Int.fract_add_intCast]

lemma distT_int (k : ℤ) : distT (k : ℝ) = 0 := by
  simp [distT]

lemma distT_le_abs_sub_int (t : ℝ) (k : ℤ) : distT t ≤ |t - k| := by
  have h1 : distT t = distT (t - k) := by
    simpa [sub_eq_add_neg] using (distT_add_int t (-k)).symm
  rw [h1]
  set u := t - k
  have hfl : Int.fract u = u - ⌊u⌋ := rfl
  rcases le_or_gt 0 u with hu | hu
  · by_cases hu1 : u < 1
    · have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu, hu1⟩
      rw [distT, hfr, abs_of_nonneg hu]
      exact min_le_left _ _
    · push Not at hu1
      exact le_trans (distT_le_half u) (by rw [abs_of_nonneg hu]; linarith)
  · by_cases hu1 : -1 ≤ u
    · have hfl_eq : ⌊u⌋ = -1 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨hu1, hu⟩
      have hfr : Int.fract u = u + 1 := by rw [hfl, hfl_eq]; norm_num
      rw [distT, hfr, abs_of_neg hu]
      exact le_trans (min_le_right _ _) (by linarith)
    · push Not at hu1
      exact le_trans (distT_le_half u) (by rw [abs_of_neg hu]; linarith)

lemma distT_le_abs (t : ℝ) : distT t ≤ |t| := by
  simpa using distT_le_abs_sub_int t 0

lemma exists_int_distT (t : ℝ) : ∃ k : ℤ, |t - k| = distT t := by
  unfold distT
  by_cases h : Int.fract t ≤ 1 - Int.fract t
  · refine ⟨⌊t⌋, ?_⟩
    rw [min_eq_left h]
    have hfr : t - (⌊t⌋ : ℝ) = Int.fract t := rfl
    rw [hfr, abs_of_nonneg (Int.fract_nonneg t)]
  · push Not at h
    refine ⟨⌊t⌋ + 1, ?_⟩
    rw [min_eq_right h.le]
    have hsub : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract t) := by
      have : Int.fract t = t - ⌊t⌋ := rfl
      push_cast; linarith
    rw [hsub, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one t])]

lemma distT_neg (t : ℝ) : distT (-t) = distT t := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := exists_int_distT t
    calc distT (-t) ≤ |-t - (-k : ℤ)| := distT_le_abs_sub_int (-t) (-k)
      _ = |-(t - k)| := by push_cast; ring_nf
      _ = |t - k| := abs_neg _
      _ = distT t := hk
  · obtain ⟨k, hk⟩ := exists_int_distT (-t)
    calc distT t ≤ |t - (-k : ℤ)| := distT_le_abs_sub_int t (-k)
      _ = |-((-t) - k)| := by push_cast; ring_nf
      _ = |-t - k| := abs_neg _
      _ = distT (-t) := hk

lemma distT_add_le (a b : ℝ) : distT (a + b) ≤ distT a + distT b := by
  obtain ⟨ka, hka⟩ := exists_int_distT a
  obtain ⟨kb, hkb⟩ := exists_int_distT b
  calc distT (a + b) ≤ |(a + b) - (ka + kb : ℤ)| := distT_le_abs_sub_int (a + b) (ka + kb)
    _ = |(a - ka) + (b - kb)| := by push_cast; ring_nf
    _ ≤ |a - ka| + |b - kb| := abs_add_le _ _
    _ = distT a + distT b := by rw [hka, hkb]

lemma distT_sub_le (a b : ℝ) : distT (a - b) ≤ distT a + distT b := by
  rw [sub_eq_add_neg]
  exact le_trans (distT_add_le a (-b)) (by rw [distT_neg])

lemma distT_nsmul_le (n : ℕ) (t : ℝ) : distT ((n : ℝ) * t) ≤ (n : ℝ) * distT t := by
  induction n with
  | zero => simp [distT]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul]
    exact le_trans (distT_add_le _ _) (by linarith)

lemma distT_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : distT t = |t| := by
  apply le_antisymm (distT_le_abs t)
  obtain ⟨k, hk⟩ := exists_int_distT t
  rw [← hk]
  rcases eq_or_ne k 0 with rfl | hne
  · simp
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have htri : |(k : ℝ)| - |t| ≤ |t - k| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) t
      rw [abs_sub_comm] at this
      linarith
    linarith [abs_nonneg t]

lemma two_mul_distT_le_abs_sin_pi (t : ℝ) : 2 * distT t ≤ |Real.sin (Real.pi * t)| := by
  obtain ⟨k, hk⟩ := exists_int_distT t
  have hper : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * (t - k))| := by
    have h1 : Real.pi * t = Real.pi * (t - k) + k * Real.pi := by ring
    rw [h1, Real.sin_add_int_mul_pi, abs_mul]
    have : |(-1 : ℝ) ^ k| = 1 := by
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, zpow_mul]; norm_num
      · rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [this, one_mul]
  rw [hper, ← hk]
  set u := |t - k|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu_half : u ≤ 1 / 2 := hk.symm ▸ distT_le_half t
  have hsin_eq : |Real.sin (Real.pi * (t - k))| = Real.sin (Real.pi * u) := by
    rcases le_or_gt 0 (t - k) with h | h
    · have hu_eq : u = t - k := abs_of_nonneg h
      rw [← hu_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]))]
    · have hu_eq : u = -(t - k) := abs_of_neg h
      have hneg : Real.pi * (t - k) = -(Real.pi * u) := by rw [hu_eq]; ring
      rw [hneg, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos]))]
  rw [hsin_eq]
  have hpi := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith [Real.pi_pos])
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc 2 * u = 2 / Real.pi * (Real.pi * u) := by field_simp [hpi_ne]
    _ ≤ Real.sin (Real.pi * u) := hpi

lemma four_mul_distT_le_norm_e_sub_one (t : ℝ) : 4 * distT t ≤ ‖e t - 1‖ := by
  rw [norm_e_sub_one_eq]
  linarith [two_mul_distT_le_abs_sin_pi t]

/-! ### 2. Lemma 2.3: Gap-to-entropy -/

lemma complexity_bound_of_forbid_zero_block (b : ℕ) (hb : 2 ≤ b) (ξ : ℝ) (N₀ q : ℕ) (hq : 1 ≤ q)
    (hforbid : ∀ m : ℕ, N₀ ≤ m → ∃ j : Fin q, digit b ξ (m + j.1) ≠ 0) (n : ℕ) :
    complexity b ξ n ≤ N₀ + b ^ (n - q * (n / q)) * (b ^ q - 1) ^ (n / q) := by
  unfold complexity
  let early : Set (Fin n → ℕ) :=
    Set.image (fun j : ℕ => fun i : Fin n => digit b ξ (j + i.1)) (Finset.range N₀ : Set ℕ)
  let tail : Set (Fin n → ℕ) :=
    {w : Fin n → ℕ | (∀ i : Fin n, w i < b) ∧
      ∀ t : Fin (n / q), ∃ j : Fin q, w ⟨t.1 * q + j.1, by
        have ht := t.2; have hj := j.2
        have hmul : t.1 * q + q ≤ (n / q) * q := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right q ht
        have hle : (n / q) * q ≤ n := Nat.div_mul_le_self n q
        omega⟩ ≠ 0}
  have hsub : blocks b ξ n ⊆ early ∪ tail := by
    rintro w ⟨j, rfl⟩
    by_cases hj : j < N₀
    · left; exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · right
      refine ⟨fun i => digit_lt b hb ξ (j + i.1), fun t => ?_⟩
      obtain ⟨r, hr⟩ := hforbid (j + t.1 * q) (by omega)
      refine ⟨r, ?_⟩
      simpa [Nat.add_assoc] using hr
  have hearly_fin : early.Finite := (Finset.finite_toSet _).image _
  have htail_fin : tail.Finite := (boundedBlocks'_finite b n).subset (fun _ hw => hw.1)
  have hearly_card : early.ncard ≤ N₀ := by
    calc early.ncard ≤ (Finset.range N₀ : Set ℕ).ncard := Set.ncard_image_le (Finset.finite_toSet _)
      _ = N₀ := by rw [Set.ncard_coe_finset, Finset.card_range]
  -- Count `tail` by encoding into `(Fin (n - q * (n / q)) → Fin b) × (Fin (n / q) → {u : Fin q → Fin b // ∃ j, (u j).1 ≠ 0})`
  let NonZeroQ := {u : Fin q → Fin b // ∃ j : Fin q, (u j).1 ≠ 0}
  let enc : tail → (Fin (n - q * (n / q)) → Fin b) × (Fin (n / q) → NonZeroQ) := fun ⟨w, hw1, hw2⟩ =>
    (fun r => ⟨w ⟨q * (n / q) + r.1, by
        have hr := r.2; have hle : q * (n / q) ≤ n := Nat.mul_div_le n q; omega⟩, hw1 _⟩,
     fun t => ⟨fun j => ⟨w ⟨t.1 * q + j.1, by
        have ht := t.2; have hj := j.2
        have hmul : t.1 * q + q ≤ (n / q) * q := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right q ht
        have hle : (n / q) * q ≤ n := Nat.div_mul_le_self n q; omega⟩, hw1 _⟩, hw2 t⟩)
  have henc_inj : Function.Injective enc := by
    intro ⟨w₁, h1a, h1b⟩ ⟨w₂, h2a, h2b⟩ heq
    apply Subtype.ext
    funext i
    by_cases hi : i.1 < q * (n / q)
    · have ht : i.1 / q < n / q := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
        rwa [mul_comm]
      have hj : i.1 % q < q := Nat.mod_lt _ (by omega)
      have h2 := congrFun (congrArg Prod.snd heq) ⟨i.1 / q, ht⟩
      have h3 := congrFun (congrArg Subtype.val h2) ⟨i.1 % q, hj⟩
      have hidx : (⟨(i.1 / q) * q + i.1 % q, by
        have hmul : (i.1 / q) * q + q ≤ (n / q) * q := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right q ht
        have hle : (n / q) * q ≤ n := Nat.div_mul_le_self n q; omega⟩ : Fin n) = i := by
        apply Fin.ext
        have := Nat.div_add_mod i.1 q
        linarith [Nat.mul_comm q (i.1 / q)]
      have hval := congrArg Fin.val h3
      dsimp [enc] at hval
      rwa [hidx] at hval
    · have hr : i.1 - q * (n / q) < n - q * (n / q) := by omega
      have h1 := congrFun (congrArg Prod.fst heq) ⟨i.1 - q * (n / q), hr⟩
      have hidx : (⟨q * (n / q) + (i.1 - q * (n / q)), by
        have hle : q * (n / q) ≤ n := Nat.mul_div_le n q; omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp; omega
      have hval := congrArg Fin.val h1
      dsimp [enc] at hval
      rwa [hidx] at hval
  have hnz_card : Fintype.card NonZeroQ = b ^ q - 1 := by
    have hcard := Fintype.card_subtype_compl (fun u : Fin q → Fin b => ∃ j : Fin q, (u j).1 ≠ 0)
    have hle : Fintype.card NonZeroQ ≤ Fintype.card (Fin q → Fin b) := Fintype.card_subtype_le _
    have hzero : Fintype.card {u : Fin q → Fin b // ¬ ∃ j, (u j).1 ≠ 0} = 1 := by
      haveI : Unique {u : Fin q → Fin b // ¬ ∃ j, (u j).1 ≠ 0} :=
        { default := ⟨fun _ => ⟨0, by omega⟩, by simp⟩
          uniq := fun ⟨u, hu⟩ => by
            apply Subtype.ext; funext j; apply Fin.ext
            push Not at hu; exact hu j }
      exact Fintype.card_unique
    rw [hzero, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    change Fintype.card {u : Fin q → Fin b // ∃ j, (u j).1 ≠ 0} = _
    omega
  have htail_card : tail.ncard ≤ b ^ (n - q * (n / q)) * (b ^ q - 1) ^ (n / q) := by
    haveI : Fintype tail := htail_fin.fintype
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_injective enc henc_inj
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, hnz_card] at hle
    exact hle
  calc (blocks b ξ n).ncard
      ≤ (early ∪ tail).ncard := Set.ncard_le_ncard hsub (hearly_fin.union htail_fin)
    _ ≤ early.ncard + tail.ncard := Set.ncard_union_le early tail
    _ ≤ N₀ + b ^ (n - q * (n / q)) * (b ^ q - 1) ^ (n / q) := Nat.add_le_add hearly_card htail_card

lemma entropy_lt_one_of_orbit_gap (s : ℕ) (hs : 2 ≤ s) (ξ : ℝ) (δ : ℝ) (hδ : 0 < δ) (N₀ : ℕ)
    (hgap : ∀ m : ℕ, N₀ ≤ m → δ ≤ distT ((s : ℝ) ^ m * ξ)) :
    entropy s ξ < 1 := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  -- Step 1: Fekete's lemma gives convergence of `logb s (complexity s ξ n) / n`
  let u : ℕ → ℝ := fun n => Real.logb (s : ℝ) (complexity s ξ n : ℝ)
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n =>
    Real.logb_nonneg hs1 (by exact_mod_cast complexity_pos s hs ξ n)
  have hu_subadd : Subadditive u := by
    intro n m
    dsimp [u]
    have h1 : (1 : ℝ) ≤ (complexity s ξ (n + m) : ℝ) := by exact_mod_cast complexity_pos s hs ξ _
    have h2 : (1 : ℝ) ≤ (complexity s ξ n : ℝ) := by exact_mod_cast complexity_pos s hs ξ _
    have h3 : (1 : ℝ) ≤ (complexity s ξ m : ℝ) := by exact_mod_cast complexity_pos s hs ξ _
    calc Real.logb (s : ℝ) (complexity s ξ (n + m) : ℝ)
        ≤ Real.logb (s : ℝ) ((complexity s ξ n : ℝ) * (complexity s ξ m : ℝ)) :=
          Real.logb_le_logb_of_le hs1 (by positivity) (by exact_mod_cast complexity_submult s hs ξ n m)
      _ = Real.logb (s : ℝ) (complexity s ξ n : ℝ) + Real.logb (s : ℝ) (complexity s ξ m : ℝ) :=
          Real.logb_mul (by positivity) (by positivity)
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)
  have htend : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (nhds hu_subadd.lim) :=
    hu_subadd.tendsto_lim hbdd
  have hent_eq : entropy s ξ = hu_subadd.lim := htend.limUnder_eq
  rw [hent_eq]
  -- Step 2: Choose q ≥ 1 with s^(-q) < δ
  obtain ⟨q, hq_lt⟩ : ∃ q : ℕ, 1 ≤ q ∧ 1 / (s : ℝ) ^ q < δ := by
    have ht0 : Tendsto (fun k : ℕ => (1 : ℝ) / (s : ℝ) ^ k) atTop (nhds 0) := by
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (s : ℝ)⁻¹)
          (inv_lt_one_of_one_lt₀ hs1)
    obtain ⟨k, hk⟩ := (ht0.eventually (Iio_mem_nhds hδ)).exists_forall_of_atTop
    exact ⟨max k 1, le_max_right _ _, hk (max k 1) (le_max_left _ _)⟩
  rcases hq_lt with ⟨hq1, hsq_lt⟩
  -- Step 3: For every m ≥ N₀, block 0^q cannot occur at m
  have hforbid : ∀ m : ℕ, N₀ ≤ m → ∃ j : Fin q, digit s ξ (m + j.1) ≠ 0 := by
    intro m hm
    by_contra h
    push Not at h
    have hps := fract_partial_sum s hs ξ m q
    have hsum0 : (∑ j ∈ Finset.range q, (digit s ξ (m + j) : ℝ) / (s : ℝ) ^ (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [h ⟨j, Finset.mem_range.mp hj⟩]; simp
    rw [hsum0, zero_add] at hps
    have hfr_lt : Int.fract ((s : ℝ) ^ m * ξ) < 1 / (s : ℝ) ^ q := by
      rw [hps]
      exact div_lt_div_of_pos_right (Int.fract_lt_one _) (by positivity)
    have hdist_le : distT ((s : ℝ) ^ m * ξ) ≤ Int.fract ((s : ℝ) ^ m * ξ) := min_le_left _ _
    linarith [hgap m hm]
  -- Step 4: Bound lim ≤ log_s(s^q - 1) / q < 1
  have hsq_pos : (1 : ℝ) ≤ ((s ^ q - 1 : ℕ) : ℝ) := by
    have : 2 ≤ s ^ q := le_trans hs (Nat.le_self_pow (by omega) s)
    exact_mod_cast (by omega : 1 ≤ s ^ q - 1)
  have htarget_lt : Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (q : ℝ))]
    have hlt_sq : ((s ^ q - 1 : ℕ) : ℝ) < (s : ℝ) ^ q := by
      have : s ^ q - 1 < s ^ q := Nat.sub_lt (by positivity) Nat.one_pos
      exact_mod_cast this
    calc Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ)
        < Real.logb (s : ℝ) ((s : ℝ) ^ q) := Real.logb_lt_logb hs1 (by positivity) hlt_sq
      _ = (q : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hs1, mul_one]
  -- Use subsequence n = k * q to bound `hu_subadd.lim`
  have hsubseq : Tendsto (fun k : ℕ => u (k * q) / ((k * q : ℕ) : ℝ)) atTop (nhds hu_subadd.lim) :=
    htend.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by nlinarith⟩)
  have hbound : ∀ᶠ k : ℕ in atTop,
      u (k * q) / ((k * q : ℕ) : ℝ) ≤
        Real.logb (s : ℝ) ((N₀ + 1 : ℝ)) / ((k * q : ℕ) : ℝ) +
          Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ) / (q : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hc := complexity_bound_of_forbid_zero_block s hs ξ N₀ q hq1 hforbid (k * q)
    have hdiv : (k * q) / q = k := Nat.mul_div_cancel k (by omega)
    rw [hdiv, Nat.mul_comm q k, Nat.sub_self, pow_zero, one_mul] at hc
    have hpow_ge1 : (1 : ℝ) ≤ (((s ^ q - 1 : ℕ) : ℝ)) ^ k := one_le_pow₀ hsq_pos
    have hle_prod : (complexity s ξ (k * q) : ℝ) ≤ (N₀ + 1 : ℝ) * (((s ^ q - 1 : ℕ) : ℝ)) ^ k := by
      have hc' : (complexity s ξ (k * q) : ℝ) ≤ (N₀ : ℝ) + (((s ^ q - 1 : ℕ) : ℝ)) ^ k := by
        exact_mod_cast hc
      nlinarith
    have hlog := Real.logb_le_logb_of_le hs1 (by exact_mod_cast complexity_pos s hs ξ (k * q)) hle_prod
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hlog
    have hkq_pos : (0 : ℝ) < ((k * q : ℕ) : ℝ) := by positivity
    have h1 := div_le_div_of_nonneg_right hlog hkq_pos.le
    have h2 : (k : ℝ) * Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ) / ((k * q : ℕ) : ℝ) =
        Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ) / (q : ℝ) := by
      push_cast
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk0]
    rw [add_div, h2] at h1
    exact h1
  have hrhs : Tendsto (fun k : ℕ =>
      Real.logb (s : ℝ) ((N₀ + 1 : ℝ)) / ((k * q : ℕ) : ℝ) +
        Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ) / (q : ℝ)) atTop
      (nhds (0 + Real.logb (s : ℝ) ((s ^ q - 1 : ℕ) : ℝ) / (q : ℝ))) := by
    apply Tendsto.add _ tendsto_const_nhds
    have hdiv0 : Tendsto (fun k : ℕ => ((k * q : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by nlinarith⟩))
    simpa [div_eq_mul_inv] using hdiv0.const_mul (Real.logb (s : ℝ) ((N₀ + 1 : ℝ)))
  have hlim_le := le_of_tendsto_of_tendsto hsubseq hrhs hbound
  linarith

lemma entropy_lt_one_of_multDependent_gap (s s' : ℕ) (hs : 2 ≤ s) (hs' : 2 ≤ s')
    (hdep : MultDependent s s') (ξ : ℝ) (δ : ℝ) (hδ : 0 < δ) (N₀ : ℕ)
    (hgap : ∀ n : ℕ, N₀ ≤ n → δ ≤ distT ((s : ℝ) ^ n * ξ)) :
    entropy s' ξ < 1 := by
  rcases hdep with ⟨c, a, hc, ha, hpow⟩
  -- s^c = s'^a
  have hδ' : 0 < δ / (s' : ℝ) ^ a := by positivity
  apply entropy_lt_one_of_orbit_gap s' hs' ξ (δ / (s' : ℝ) ^ a) hδ' (a * N₀)
  intro m hm
  let j : ℕ := (m + a - 1) / a
  let t : ℕ := a * j - m
  have ht_lt : t < a := by
    dsimp [t, j]
    have h1 : a * ((m + a - 1) / a) + (m + a - 1) % a = m + a - 1 := Nat.div_add_mod (m + a - 1) a
    have h2 : (m + a - 1) % a < a := Nat.mod_lt _ (by omega)
    omega
  have hmt : m + t = a * j := by
    dsimp [t, j]
    have h1 : a * ((m + a - 1) / a) + (m + a - 1) % a = m + a - 1 := Nat.div_add_mod (m + a - 1) a
    have h2 : (m + a - 1) % a < a := Nat.mod_lt _ (by omega)
    omega
  have hj_ge : N₀ ≤ j := by
    have : a * N₀ ≤ a * j := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hcj_ge : N₀ ≤ c * j := le_trans hj_ge (Nat.le_mul_of_pos_left j (by omega))
  have heq : (s' : ℝ) ^ (m + t) = (s : ℝ) ^ (c * j) := by
    rw [hmt, pow_mul, pow_mul]
    have hpowR : (s : ℝ) ^ c = (s' : ℝ) ^ a := by exact_mod_cast hpow
    rw [hpowR]
  have h1 : distT ((s : ℝ) ^ (c * j) * ξ) ≤ ((s' ^ t : ℕ) : ℝ) * distT ((s' : ℝ) ^ m * ξ) := by
    have : (s : ℝ) ^ (c * j) * ξ = ((s' ^ t : ℕ) : ℝ) * ((s' : ℝ) ^ m * ξ) := by
      rw [← heq, Nat.cast_pow, ← mul_assoc, ← pow_add, Nat.add_comm t m]
    rw [this]
    exact distT_nsmul_le (s' ^ t) ((s' : ℝ) ^ m * ξ)
  have hst_le : ((s' ^ t : ℕ) : ℝ) ≤ (s' : ℝ) ^ a := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ s')) ht_lt.le
  have h2 := hgap (c * j) hcj_ge
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (s' : ℝ) ^ a)]
  calc δ ≤ distT ((s : ℝ) ^ (c * j) * ξ) := h2
    _ ≤ ((s' ^ t : ℕ) : ℝ) * distT ((s' : ℝ) ^ m * ξ) := h1
    _ ≤ (s' : ℝ) ^ a * distT ((s' : ℝ) ^ m * ξ) :=
      mul_le_mul_of_nonneg_right hst_le (distT_nonneg _)
    _ = distT ((s' : ℝ) ^ m * ξ) * (s' : ℝ) ^ a := mul_comm _ _

/-! ### 3. Weyl's criterion for normality -/

lemma digit_block_iff_fract_mem (r : ℕ) (hr : 2 ≤ r) (ξ : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (w : Fin k → ℕ) (hw : ∀ i : Fin k, w i < r) (j : ℕ) :
    (∀ i : Fin k, digit r ξ (j + i.1) = w i) ↔
      let a : ℕ := ∑ i : Fin k, w i * r ^ (k - 1 - i.1)
      (a : ℝ) / (r : ℝ) ^ k ≤ Int.fract ((r : ℝ) ^ j * ξ) ∧
        Int.fract ((r : ℝ) ^ j * ξ) < ((a : ℝ) + 1) / (r : ℝ) ^ k := by
  dsimp only
  let a : ℕ := ∑ i : Fin k, w i * r ^ (k - 1 - i.1)
  let a' : ℕ := ∑ i : Fin k, digit r ξ (j + i.1) * r ^ (k - 1 - i.1)
  have hps := fract_partial_sum r hr ξ j k
  have hsum_eq : (∑ i ∈ Finset.range k, (digit r ξ (j + i) : ℝ) / (r : ℝ) ^ (i + 1)) =
      (a' : ℝ) / (r : ℝ) ^ k := by
    rw [Finset.sum_range, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    push_cast
    have hi : (i.1 + 1) + (k - 1 - i.1) = k := by omega
    have hpow : (r : ℝ) ^ k = (r : ℝ) ^ (i.1 + 1) * (r : ℝ) ^ (k - 1 - i.1) := by rw [← pow_add, hi]
    rw [hpow]
    field_simp [hr_ne]
  have hfr_lo : (a' : ℝ) / (r : ℝ) ^ k ≤ Int.fract ((r : ℝ) ^ j * ξ) := by
    rw [hps, hsum_eq]
    linarith [div_nonneg (Int.fract_nonneg ((r : ℝ) ^ (j + k) * ξ)) (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ k)]
  have hfr_hi : Int.fract ((r : ℝ) ^ j * ξ) < ((a' : ℝ) + 1) / (r : ℝ) ^ k := by
    rw [hps, hsum_eq, add_div]
    linarith [div_lt_div_of_pos_right (Int.fract_lt_one ((r : ℝ) ^ (j + k) * ξ)) (by positivity : (0 : ℝ) < (r : ℝ) ^ k)]
  -- Base-r digits uniquely determine the sum ∑ d_i r^(k-1-i)
  have hbase_inj : ∀ d₁ d₂ : Fin k → ℕ, (∀ i, d₁ i < r) → (∀ i, d₂ i < r) →
      (∑ i : Fin k, d₁ i * r ^ (k - 1 - i.1) = ∑ i : Fin k, d₂ i * r ^ (k - 1 - i.1)) → d₁ = d₂ := by
    intro d₁ d₂ h1 h2 heq
    -- Prove by strong induction on `t = k - 1 - i.1` (from top digit `i = 0` down to `k - 1`)
    have hstep : ∀ m : ℕ, ∀ i : Fin k, i.1 < m → d₁ i = d₂ i := by
      intro m
      induction m with
      | zero => intro i hi; omega
      | succ m ih =>
        intro i hi
        by_cases him : i.1 < m
        · exact ih i him
        · have him_eq : i.1 = m := by omega
          have hm_lt : m < k := by omega
          by_contra hne
          -- Sum of lower digits is strictly less than r^(k - 1 - m)
          have htail : ∀ d : Fin k → ℕ, (∀ l, d l < r) →
              ∑ l ∈ Finset.univ.filter (fun l : Fin k => m < l.1), d l * r ^ (k - 1 - l.1) <
                r ^ (k - 1 - m) := by
            intro d hd
            have hbound : ∑ l ∈ Finset.univ.filter (fun l : Fin k => m < l.1), d l * r ^ (k - 1 - l.1) ≤
                ∑ t ∈ Finset.range (k - 1 - m), (r - 1) * r ^ t := by
              have h1' : ∑ l ∈ Finset.univ.filter (fun l : Fin k => m < l.1), d l * r ^ (k - 1 - l.1) ≤
                  ∑ l ∈ Finset.univ.filter (fun l : Fin k => m < l.1), (r - 1) * r ^ (k - 1 - l.1) := by
                refine Finset.sum_le_sum fun l _ => Nat.mul_le_mul_right _ (by have := hd l; omega)
              refine le_trans h1' (le_of_eq ?_)
              refine Finset.sum_bij (fun l _ => k - 1 - l.1) ?_ ?_ ?_ ?_
              · intro l hl; rw [Finset.mem_filter] at hl; rw [Finset.mem_range]; omega
              · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_filter] at hl₁ hl₂; apply Fin.ext; omega
              · intro t ht; rw [Finset.mem_range] at ht
                refine ⟨⟨k - 1 - t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
              · intro _ _; rfl
            have hgeom : ∀ s : ℕ, ∑ t ∈ Finset.range s, (r - 1) * r ^ t + 1 = r ^ s := by
              intro s
              induction s with
              | zero => simp
              | succ s ihs =>
                rw [Finset.sum_range_succ, pow_succ]
                have hmul : (r - 1) * r ^ s + r ^ s = r ^ s * r := by
                  rcases r with _ | r'
                  · omega
                  · simp only [Nat.add_sub_cancel]; ring
                omega
            have := hgeom (k - 1 - m)
            omega
          -- Split both sums into `< m`, `= m`, `> m`
          have hsplit : ∀ d : Fin k → ℕ,
              ∑ l : Fin k, d l * r ^ (k - 1 - l.1) =
                (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.1 < m), d l * r ^ (k - 1 - l.1)) +
                d i * r ^ (k - 1 - m) +
                (∑ l ∈ Finset.univ.filter (fun l : Fin k => m < l.1), d l * r ^ (k - 1 - l.1)) := by
            intro d
            have hpart : Finset.univ =
                (Finset.univ.filter (fun l : Fin k => l.1 < m)) ∪
                ({i} ∪ Finset.univ.filter (fun l : Fin k => m < l.1)) := by
              ext l; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                Finset.mem_singleton, true_and, true_iff]
              rcases lt_trichotomy l.1 m with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl (Fin.ext (by omega)))
              · exact Or.inr (Or.inr h)
            have hdisj1 : Disjoint (Finset.univ.filter (fun l : Fin k => l.1 < m))
                ({i} ∪ Finset.univ.filter (fun l : Fin k => m < l.1)) := by
              rw [Finset.disjoint_left]; intro l hl; simp at hl ⊢; omega
            have hdisj2 : Disjoint ({i} : Finset (Fin k))
                (Finset.univ.filter (fun l : Fin k => m < l.1)) := by
              rw [Finset.disjoint_left]; intro l hl; simp at hl ⊢; subst hl; omega
            conv_lhs => rw [hpart]
            rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, him_eq]
            ring
          rw [hsplit d₁, hsplit d₂] at heq
          have hpre : ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.1 < m), d₁ l * r ^ (k - 1 - l.1) =
              ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.1 < m), d₂ l * r ^ (k - 1 - l.1) :=
            Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_filter.mp hl).2]
          rw [hpre] at heq
          have ht1 := htail d₁ h1
          have ht2 := htail d₂ h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (d₁ i + 1) * r ^ (k - 1 - m) ≤ d₂ i * r ^ (k - 1 - m) :=
              Nat.mul_le_mul_right _ hlt
            rw [add_mul, one_mul] at this
            omega
          · have : (d₂ i + 1) * r ^ (k - 1 - m) ≤ d₁ i * r ^ (k - 1 - m) :=
              Nat.mul_le_mul_right _ hgt
            rw [add_mul, one_mul] at this
            omega
    funext i
    exact hstep k i i.2
  constructor
  · intro h
    have ha_eq : a' = a := Finset.sum_congr rfl fun i _ => by rw [h i]
    change (a : ℝ) / (r : ℝ) ^ k ≤ Int.fract ((r : ℝ) ^ j * ξ) ∧
      Int.fract ((r : ℝ) ^ j * ξ) < ((a : ℝ) + 1) / (r : ℝ) ^ k
    rw [← ha_eq]; exact ⟨hfr_lo, hfr_hi⟩
  · rintro ⟨hlo, hhi⟩
    have ha_eq : a' = a := by
      have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
      have h1 : (a : ℝ) < (a' : ℝ) + 1 := by
        have := lt_of_le_of_lt hlo hfr_hi
        rwa [div_lt_div_iff_of_pos_right hrk_pos] at this
      have h2 : (a' : ℝ) < (a : ℝ) + 1 := by
        have := lt_of_le_of_lt hfr_lo hhi
        rwa [div_lt_div_iff_of_pos_right hrk_pos] at this
      have h1' : a < a' + 1 := by exact_mod_cast h1
      have h2' : a' < a + 1 := by exact_mod_cast h2
      omega
    have hfun := hbase_inj (fun i => digit r ξ (j + i.1)) w
      (fun i => digit_lt r hr ξ (j + i.1)) hw ha_eq
    intro i; exact congrFun hfun i

/-- Weyl equidistribution for any 1-periodic continuous function `f : C(AddCircle 1, ℂ)`. -/
lemma tendsto_avg_continuous_of_weyl (u : ℕ → ℝ)
    (hweyl : ∀ t : ℕ, 1 ≤ t →
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, e ((t : ℝ) * u j)) / (N : ℂ)) atTop (nhds 0))
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ))
      atTop (nhds (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  -- Step 1: Extend hweyl to all nonzero `t : ℤ`
  have hweyl_int : ∀ t : ℤ, t ≠ 0 →
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, fourier (T := (1 : ℝ)) t (u j : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (nhds 0) := by
    intro t ht
    have hf_eq : ∀ (k : ℤ) (x : ℝ),
        fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) = e ((k : ℝ) * x) := by
      intro k x
      simp only [fourier_coe_apply, div_one, e]
      congr 1; push_cast; ring
    rcases Int.natAbs_eq t with h | h
    · have hk_pos : 1 ≤ t.natAbs := by omega
      have hlim := hweyl t.natAbs hk_pos
      refine hlim.congr fun N => ?_
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf_eq t (u j)]
      have ht_eq : (t : ℝ) = (t.natAbs : ℝ) := by rw [← Int.cast_natCast, ← h]
      rw [ht_eq]
    · have hk_pos : 1 ≤ t.natAbs := by omega
      have hlim := (continuous_star.tendsto (0 : ℂ)).comp (hweyl t.natAbs hk_pos)
      rw [star_zero] at hlim
      refine hlim.congr fun N => ?_
      simp only [Function.comp_apply, star_div₀, star_sum]
      have hNstar : star (N : ℂ) = (N : ℂ) := by simp
      rw [hNstar]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf_eq t (u j), star_e]
      have ht_eq : (t : ℝ) = -(t.natAbs : ℝ) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
      rw [ht_eq]; congr 1; ring
  -- Step 2: Value of integral of `fourier t` on `0..1`
  have hint_fourier : ∀ t : ℤ,
      (∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ)) t (x : AddCircle (1 : ℝ))) =
        if t = 0 then 1 else 0 := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp
    · rw [if_neg ht]
      have hfc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) t) 0
      rw [Pi.single_eq_of_ne (Ne.symm ht), fourierCoeff_eq_intervalIntegral _ 0 0] at hfc
      simpa using hfc
  -- Step 3: Holds for every trig polynomial `P ∈ Submodule.span ℂ (Set.range fourier)`
  have hpoly : ∀ P : C(AddCircle (1 : ℝ), ℂ),
      P ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) →
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ))
        atTop (nhds (∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)))) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨t, rfl⟩
      rw [hint_fourier t]
      by_cases ht : t = 0
      · subst ht
        simp only [fourier_zero, ContinuousMap.coe_one, Pi.one_apply, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one, ite_true]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        exact (div_self (by exact_mod_cast (by omega : N ≠ 0))).symm
      · rw [if_neg ht]
        exact hweyl_int t ht
    | zero => simp [tendsto_const_nhds]
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      have hcont₁ : Continuous (fun x : ℝ => g₁ (x : AddCircle (1 : ℝ))) :=
        g₁.continuous.comp (AddCircle.continuous_mk' _)
      have hcont₂ : Continuous (fun x : ℝ => g₂ (x : AddCircle (1 : ℝ))) :=
        g₂.continuous.comp (AddCircle.continuous_mk' _)
      have hsum := ih₁.add ih₂
      rw [← intervalIntegral.integral_add (hcont₁.intervalIntegrable 0 1) (hcont₂.intervalIntegrable 0 1)] at hsum
      refine hsum.congr fun N => ?_
      simp [Finset.sum_add_distrib, add_div]
    | smul c g _ ih =>
      have hmul := ih.const_mul c
      rw [← intervalIntegral.integral_const_mul] at hmul
      refine hmul.congr fun N => ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  -- Step 4: ε/3 approximation using `span_fourier_closure_eq_top`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨P, hP_mem, hdist⟩ := hdense (ε / 3) (by positivity)
  have hP_lim := Metric.tendsto_atTop.mp (hpoly P hP_mem) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hP_lim
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hpt : ∀ x : AddCircle (1 : ℝ), ‖f x - P x‖ ≤ ε / 3 := fun x => by
    have hle : ‖f x - P x‖ ≤ ‖f - P‖ := ContinuousMap.norm_coe_le_norm (f - P) x
    rw [dist_eq_norm] at hdist
    linarith
  have havg_diff : ‖(∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
      (∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ)‖ ≤ ε / 3 := by
    rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_iff₀ hN_pos]
    calc ‖∑ j ∈ Finset.range N, (f (u j : AddCircle (1 : ℝ)) - P (u j : AddCircle (1 : ℝ)))‖
        ≤ ∑ j ∈ Finset.range N, ‖f (u j : AddCircle (1 : ℝ)) - P (u j : AddCircle (1 : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, (ε / 3) := Finset.sum_le_sum fun j _ => hpt _
      _ = (ε / 3) * (N : ℝ) := by simp [mul_comm]
  have hint_diff : ‖(∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) -
      (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))‖ ≤ ε / 3 := by
    have hcontP : Continuous (fun x : ℝ => P (x : AddCircle (1 : ℝ))) :=
      P.continuous.comp (AddCircle.continuous_mk' _)
    have hcontf : Continuous (fun x : ℝ => f (x : AddCircle (1 : ℝ))) :=
      f.continuous.comp (AddCircle.continuous_mk' _)
    rw [← intervalIntegral.integral_sub (hcontP.intervalIntegrable 0 1) (hcontf.intervalIntegrable 0 1)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 3) (f := fun x : ℝ => P (x : AddCircle (1 : ℝ)) - f (x : AddCircle (1 : ℝ)))
      (fun x _ => by rw [norm_sub_rev]; exact hpt _)
    simpa using hle
  have hmid := hN₀ N hN0
  rw [dist_eq_norm] at hmid ⊢
  calc ‖(∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
        ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))‖
      = ‖((∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
            (∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ)) +
          ((∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
            ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) +
          ((∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) -
            ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))‖ := by congr 1; ring
    _ ≤ ‖(∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
            (∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ)‖ +
        ‖(∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
            ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))‖ +
        ‖(∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) -
            ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))‖ := by
          have ha := norm_add_le
            (((∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
                (∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ)) +
              ((∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
                ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))))
            ((∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) -
              ∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))
          have hb := norm_add_le
            ((∑ j ∈ Finset.range N, f (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
              (∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ))
            ((∑ j ∈ Finset.range N, P (u j : AddCircle (1 : ℝ))) / (N : ℂ) -
              ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)))
          linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Piecewise-linear trapezoid bump on `[0, 1]` supported in `[a, b]` (`0 < a < b < 1`) with plateau
on `[a + δ, b - δ]` (`0 < δ`, `2 * δ ≤ b - a`). -/
private noncomputable def trapReal (a b δ x : ℝ) : ℝ :=
  min 1 (max 0 (min ((x - a) / δ) ((b - x) / δ)))

private lemma trapReal_continuous (a b δ : ℝ) : Continuous (trapReal a b δ) := by
  unfold trapReal; fun_prop

private lemma trapReal_bounds (a b δ x : ℝ) : 0 ≤ trapReal a b δ x ∧ trapReal a b δ x ≤ 1 := by
  unfold trapReal
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

private lemma trapReal_eq_one {a b δ x : ℝ} (hδ : 0 < δ) (h1 : a + δ ≤ x) (h2 : x ≤ b - δ) :
    trapReal a b δ x = 1 := by
  unfold trapReal
  have ha : 1 ≤ (x - a) / δ := (one_le_div hδ).mpr (by linarith)
  have hb : 1 ≤ (b - x) / δ := (one_le_div hδ).mpr (by linarith)
  have hm : 1 ≤ min ((x - a) / δ) ((b - x) / δ) := le_min ha hb
  rw [max_eq_right (le_trans (by norm_num) hm), min_eq_left hm]

private lemma trapReal_eq_zero_of_le {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a) :
    trapReal a b δ x = 0 := by
  unfold trapReal
  have ha : (x - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hm : min ((x - a) / δ) ((b - x) / δ) ≤ 0 := le_trans (min_le_left _ _) ha
  rw [max_eq_left hm]; norm_num

private lemma trapReal_eq_zero_of_ge {a b δ x : ℝ} (hδ : 0 < δ) (hx : b ≤ x) :
    trapReal a b δ x = 0 := by
  unfold trapReal
  have hb : (b - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hm : min ((x - a) / δ) ((b - x) / δ) ≤ 0 := le_trans (min_le_right _ _) hb
  rw [max_eq_left hm]; norm_num

private noncomputable def trapCircle (a b δ : ℝ) (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ) :
    C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ => (trapReal a b δ x : ℂ)), by
    haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
    apply AddCircle.liftIco_zero_continuous
    · rw [trapReal_eq_zero_of_le hδ ha.le, trapReal_eq_zero_of_ge hδ hb.le]
    · exact (Complex.continuous_ofReal.comp (trapReal_continuous a b δ)).continuousOn⟩

private lemma trapCircle_apply (a b δ : ℝ) (ha : 0 < a) (hb : b < 1) (hδ : 0 < δ) (x : ℝ) :
    trapCircle a b δ ha hb hδ (x : AddCircle (1 : ℝ)) = (trapReal a b δ (Int.fract x) : ℂ) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hmem : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have heq : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊x⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    rw [Int.fract]; push_cast; ring
  rw [heq]
  change AddCircle.liftIco (1 : ℝ) 0 (fun y : ℝ => (trapReal a b δ y : ℂ)) ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = _
  exact AddCircle.liftIco_coe_apply hmem

private lemma trapReal_integral_bounds {a b δ : ℝ} (ha : 0 < a) (hb : b < 1)
    (hδ : 0 < δ) (hab : 2 * δ ≤ b - a) :
    b - a - 2 * δ ≤ ∫ x in (0 : ℝ)..1, trapReal a b δ x ∧
      ∫ x in (0 : ℝ)..1, trapReal a b δ x ≤ b - a := by
  have hcont : Continuous (trapReal a b δ) := trapReal_continuous a b δ
  have h1 : (0 : ℝ) ≤ a := ha.le
  have h2 : a ≤ a + δ := by linarith
  have h3 : a + δ ≤ b - δ := by linarith
  have h4 : b - δ ≤ b := by linarith
  have h5 : b ≤ 1 := hb.le
  have hsplit1 : ∫ x in (0 : ℝ)..1, trapReal a b δ x =
      (∫ x in (0 : ℝ)..a, trapReal a b δ x) +
      (∫ x in a..b, trapReal a b δ x) +
      (∫ x in b..1, trapReal a b δ x) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 a)
          (hcont.intervalIntegrable a b),
        intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 b)
          (hcont.intervalIntegrable b 1)]
  have hzero1 : ∫ x in (0 : ℝ)..a, trapReal a b δ x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx; rw [Set.uIcc_of_le h1] at hx; exact trapReal_eq_zero_of_le hδ hx.2
  have hzero2 : ∫ x in b..1, trapReal a b δ x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx; rw [Set.uIcc_of_le h5] at hx; exact trapReal_eq_zero_of_ge hδ hx.1
  rw [hsplit1, hzero1, hzero2, zero_add, add_zero]
  constructor
  · have hsplit2 : ∫ x in a..b, trapReal a b δ x =
        (∫ x in a..(a + δ), trapReal a b δ x) +
        (∫ x in (a + δ)..(b - δ), trapReal a b δ x) +
        (∫ x in (b - δ)..b, trapReal a b δ x) := by
      symm
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a (a + δ))
            (hcont.intervalIntegrable (a + δ) (b - δ)),
          intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a (b - δ))
            (hcont.intervalIntegrable (b - δ) b)]
    have hnn1 : 0 ≤ ∫ x in a..(a + δ), trapReal a b δ x :=
      intervalIntegral.integral_nonneg h2 (fun x _ => (trapReal_bounds a b δ x).1)
    have hnn2 : 0 ≤ ∫ x in (b - δ)..b, trapReal a b δ x :=
      intervalIntegral.integral_nonneg h4 (fun x _ => (trapReal_bounds a b δ x).1)
    have hmid : ∫ x in (a + δ)..(b - δ), trapReal a b δ x = b - a - 2 * δ := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp; ring
      · intro x hx; rw [Set.uIcc_of_le h3] at hx; exact trapReal_eq_one hδ hx.1 hx.2
    linarith
  · calc ∫ x in a..b, trapReal a b δ x
        ≤ ∫ _x in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable a b)
            intervalIntegrable_const (fun x _ => (trapReal_bounds a b δ x).2)
      _ = b - a := by simp

/-- Weyl equidistribution for any interval `[α, β) ⊆ [0, 1)`. -/
lemma tendsto_interval_freq_of_weyl (u : ℕ → ℝ)
    (hweyl : ∀ t : ℕ, 1 ≤ t →
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, e ((t : ℝ) * u j)) / (N : ℂ)) atTop (nhds 0))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun j => α ≤ Int.fract (u j) ∧ Int.fract (u j) < β)).card : ℝ) / (N : ℝ))
      atTop (nhds (β - α)) := by
  by_cases hfull : β - α = 1
  · have hα0 : α = 0 := by linarith
    have hβ1 : β = 1 := by linarith
    subst hα0; subst hβ1
    have hcard : ∀ N : ℕ, ((Finset.range N).filter (fun j => (0 : ℝ) ≤ Int.fract (u j) ∧ Int.fract (u j) < 1)).card = N := by
      intro N
      rw [Finset.filter_true_of_mem (fun j _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩), Finset.card_range]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hcard N, sub_zero, div_self (by exact_mod_cast (by omega : N ≠ 0))]
  · -- Shift `u` by `c = (1 - (α + β)) / 2` so `[α, β)` maps to `[a, b) = [1/2 - L/2, 1/2 + L/2) ⊂ (0, 1)`
    let L : ℝ := β - α
    have hL_pos : 0 < L := by linarith
    have hL_lt1 : L < 1 := by
      have : L ≤ 1 := by linarith
      exact lt_of_le_of_ne this hfull
    let c : ℝ := (1 - (α + β)) / 2
    let u' : ℕ → ℝ := fun j => u j + c
    let a : ℝ := (1 - L) / 2
    let b : ℝ := (1 + L) / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hb_lt1 : b < 1 := by dsimp [b]; linarith
    have hab_eq : b - a = L := by dsimp [a, b]; ring
    have hweyl' : ∀ t : ℕ, 1 ≤ t →
        Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, e ((t : ℝ) * u' j)) / (N : ℂ)) atTop (nhds 0) := by
      intro t ht
      have h1 := (hweyl t ht).const_mul (e ((t : ℝ) * c))
      rw [mul_zero] at h1
      refine h1.congr fun N => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u']; rw [mul_add, e_add, mul_comm]
    -- Show `Int.fract (u j) ∈ [α, β) ↔ Int.fract (u' j) ∈ [a, b)`
    have hmem_iff : ∀ j : ℕ,
        (α ≤ Int.fract (u j) ∧ Int.fract (u j) < β) ↔
          (a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b) := by
      intro j
      have hfr_eq : Int.fract (u' j) = Int.fract (Int.fract (u j) + c) := by
        dsimp [u']
        have : u j + c = (⌊u j⌋ : ℤ) + (Int.fract (u j) + c) := by
          have := Int.floor_add_fract (u j); linarith
        rw [this, Int.fract_intCast_add]
      rw [hfr_eq]
      have hc_bound : |c| < 1 / 2 := by
        rw [abs_lt]; dsimp [c]; constructor <;> linarith
      constructor
      · rintro ⟨h1, h2⟩
        have ha_eq : α + c = a := by dsimp [a, c, L]; ring
        have hb_eq : β + c = b := by dsimp [b, c, L]; ring
        have hself : Int.fract (Int.fract (u j) + c) = Int.fract (u j) + c :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hself]; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        have ha_eq : α + c = a := by dsimp [a, c, L]; ring
        have hb_eq : β + c = b := by dsimp [b, c, L]; ring
        have hfl_range : -1 ≤ ⌊Int.fract (u j) + c⌋ ∧ ⌊Int.fract (u j) + c⌋ ≤ 1 := by
          constructor
          · rw [Int.le_floor]; push_cast; linarith [Int.fract_nonneg (u j), abs_lt.mp hc_bound]
          · have : Int.fract (u j) + c < 2 := by linarith [Int.fract_lt_one (u j), abs_lt.mp hc_bound]
            have hlt : ⌊Int.fract (u j) + c⌋ < 2 := Int.floor_lt.mpr (by exact_mod_cast this)
            omega
        have hfl0 : ⌊Int.fract (u j) + c⌋ = 0 := by
          have hfr_def : Int.fract (Int.fract (u j) + c) = Int.fract (u j) + c - ⌊Int.fract (u j) + c⌋ := rfl
          rcases lt_trichotomy ⌊Int.fract (u j) + c⌋ 0 with hlt | heq | hgt
          · have hm1 : ⌊Int.fract (u j) + c⌋ = -1 := by omega
            rw [hfr_def, hm1] at h2; push_cast at h2
            linarith [Int.fract_nonneg (u j), ha_eq, hb_eq, hα, hβ]
          · exact heq
          · have hp1 : ⌊Int.fract (u j) + c⌋ = 1 := by omega
            rw [hfr_def, hp1] at h1; push_cast at h1
            linarith [Int.fract_lt_one (u j), ha_eq, hb_eq, hα, hβ]
        have hself : Int.fract (Int.fract (u j) + c) = Int.fract (u j) + c := by
          change Int.fract (u j) + c - (⌊Int.fract (u j) + c⌋ : ℝ) = _
          rw [hfl0]; simp
        rw [hself] at h1 h2
        exact ⟨by linarith, by linarith⟩
    -- Sandwich with `trapCircle` for upper and lower bounds
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (min (a / 2) ((1 - b) / 2)) (min (L / 4) (ε / 4))
    have hδ_pos : 0 < δ := by positivity
    have hδ_a : δ ≤ a / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_b : δ ≤ (1 - b) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hδ_L : δ ≤ L / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_ε : δ ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    -- Lower bump: supported in `[a, b]`, plateau on `[a + δ, b - δ]`
    let f_lo := trapCircle a b δ ha_pos hb_lt1 hδ_pos
    -- Upper bump: supported in `[a - δ, b + δ]`, plateau on `[a, b]`
    let f_hi := trapCircle (a - δ) (b + δ) δ (by linarith) (by linarith) hδ_pos
    have hlim_lo := (Complex.continuous_re.tendsto _).comp (tendsto_avg_continuous_of_weyl u' hweyl' f_lo)
    have hlim_hi := (Complex.continuous_re.tendsto _).comp (tendsto_avg_continuous_of_weyl u' hweyl' f_hi)
    have hre_trap : ∀ (a' b' : ℝ) (ha' : 0 < a') (hb' : b' < 1),
        (∫ x in (0 : ℝ)..1, trapCircle a' b' δ ha' hb' hδ_pos (x : AddCircle (1 : ℝ))).re =
          ∫ x in (0 : ℝ)..1, trapReal a' b' δ x := by
      intro a' b' ha' hb'
      have hcongr : ∫ x in (0 : ℝ)..1, trapCircle a' b' δ ha' hb' hδ_pos (x : AddCircle (1 : ℝ)) =
          ∫ x in (0 : ℝ)..1, (trapReal a' b' δ x : ℂ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        dsimp only
        rw [trapCircle_apply]
        by_cases hx1 : x < 1
        · rw [Int.fract_eq_self.mpr ⟨hx.1, hx1⟩]
        · have hx_eq : x = 1 := le_antisymm hx.2 (not_lt.mp hx1)
          rw [hx_eq, Int.fract_one, trapReal_eq_zero_of_le hδ_pos ha'.le,
            trapReal_eq_zero_of_ge hδ_pos hb'.le]
      rw [hcongr, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hre_lo := hre_trap a b ha_pos hb_lt1
    have hre_hi := hre_trap (a - δ) (b + δ) (by linarith) (by linarith)
    have hint_lo := (trapReal_integral_bounds ha_pos hb_lt1 hδ_pos (by linarith)).1
    have hint_hi := (trapReal_integral_bounds (a := a - δ) (b := b + δ) (by linarith) (by linarith)
      hδ_pos (by linarith)).2
    have hlim_lo' := Metric.tendsto_atTop.mp hlim_lo (ε / 2) (by positivity)
    have hlim_hi' := Metric.tendsto_atTop.mp hlim_hi (ε / 2) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hlim_lo'
    obtain ⟨N₂, hN₂⟩ := hlim_hi'
    refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_max_right _ _) hN
      positivity
    have hcard_eq : ((Finset.range N).filter (fun j => α ≤ Int.fract (u j) ∧ Int.fract (u j) < β)).card =
        ((Finset.range N).filter (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b)).card := by
      congr 1; ext j; simp only [Finset.mem_filter, hmem_iff]
    have hlo_sum : ((∑ j ∈ Finset.range N, f_lo (u' j : AddCircle (1 : ℝ))) / (N : ℂ)).re ≤
        (((Finset.range N).filter (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b)).card : ℝ) / (N : ℝ) := by
      have hre_div : ((∑ j ∈ Finset.range N, f_lo (u' j : AddCircle (1 : ℝ))) / (N : ℂ)).re =
          (∑ j ∈ Finset.range N, trapReal a b δ (Int.fract (u' j))) / (N : ℝ) := by
        have hsum : ∑ j ∈ Finset.range N, f_lo (u' j : AddCircle (1 : ℝ)) =
            ((∑ j ∈ Finset.range N, trapReal a b δ (Int.fract (u' j)) : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun j _ => trapCircle_apply _ _ _ _ _ _ _
        rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hre_div]
      apply div_le_div_of_nonneg_right _ hN_pos.le
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b)]
      have h1 : ∑ j ∈ (Finset.range N).filter (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b),
          trapReal a b δ (Int.fract (u' j)) ≤
          ∑ _j ∈ (Finset.range N).filter (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => (trapReal_bounds a b δ _).2
      have h2 : ∑ j ∈ (Finset.range N).filter (fun j => ¬ (a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b)),
          trapReal a b δ (Int.fract (u' j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_filter] at hj
        by_cases ha_le : Int.fract (u' j) ≤ a
        · exact trapReal_eq_zero_of_le hδ_pos ha_le
        · have hb_le : b ≤ Int.fract (u' j) := by
            by_contra hlt; exact hj.2 ⟨(not_le.mp ha_le).le, not_le.mp hlt⟩
          exact trapReal_eq_zero_of_ge hδ_pos hb_le
      linarith
    have hhi_sum : (((Finset.range N).filter (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b)).card : ℝ) / (N : ℝ) ≤
        ((∑ j ∈ Finset.range N, f_hi (u' j : AddCircle (1 : ℝ))) / (N : ℂ)).re := by
      have hre_div : ((∑ j ∈ Finset.range N, f_hi (u' j : AddCircle (1 : ℝ))) / (N : ℂ)).re =
          (∑ j ∈ Finset.range N, trapReal (a - δ) (b + δ) δ (Int.fract (u' j))) / (N : ℝ) := by
        have hsum : ∑ j ∈ Finset.range N, f_hi (u' j : AddCircle (1 : ℝ)) =
            ((∑ j ∈ Finset.range N, trapReal (a - δ) (b + δ) δ (Int.fract (u' j)) : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun j _ => trapCircle_apply _ _ _ _ _ _ _
        rw [hsum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hre_div]
      apply div_le_div_of_nonneg_right _ hN_pos.le
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j => trapReal (a - δ) (b + δ) δ (Int.fract (u' j)))
        (Finset.filter_subset (fun j => a ≤ Int.fract (u' j) ∧ Int.fract (u' j) < b) (Finset.range N))
        (fun j _ _ => (trapReal_bounds (a - δ) (b + δ) δ (Int.fract (u' j))).1)
      refine le_trans ?_ hsub
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_filter] at hj
      have heq := trapReal_eq_one (a := a - δ) (b := b + δ) (δ := δ) hδ_pos
        (by linarith [hj.2.1]) (by linarith [hj.2.2])
      linarith
    have hd1 := hN₁ N hN1
    have hd2 := hN₂ N hN2
    simp only [Function.comp_apply, Real.dist_eq] at hd1 hd2
    rw [hre_lo] at hd1
    rw [hre_hi] at hd2
    rw [Real.dist_eq, hcard_eq]
    rw [abs_lt] at hd1 hd2 ⊢
    constructor <;> linarith

/-- Weyl's criterion: if `(∑_{j < N} e(t * r^j * ξ)) / N → 0` for all `t ≥ 1`, then `ξ` is normal
to base `r`. -/
lemma isNormalToBase_of_weyl (r : ℕ) (hr : 2 ≤ r) (ξ : ℝ)
    (hweyl : ∀ t : ℕ, 1 ≤ t →
      Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, e ((t : ℝ) * ((r : ℝ) ^ j * ξ))) / (N : ℂ))
        atTop (nhds 0)) :
    IsNormalToBase r ξ := by
  intro k hk w hw
  let a : ℕ := ∑ i : Fin k, w i * r ^ (k - 1 - i.1)
  have ha_lt : a < r ^ k := by
    have hle : a ≤ ∑ i : Fin k, (r - 1) * r ^ (k - 1 - i.1) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by have := hw i; omega)
    have hbij : ∑ i : Fin k, (r - 1) * r ^ (k - 1 - i.1) = ∑ t ∈ Finset.range k, (r - 1) * r ^ t := by
      refine Finset.sum_bij (fun i _ => k - 1 - i.1) ?_ ?_ ?_ ?_
      · intro i _; rw [Finset.mem_range]; omega
      · intro i₁ _ i₂ _ h; apply Fin.ext; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨⟨k - 1 - t, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    have hgeom : ∀ s : ℕ, ∑ t ∈ Finset.range s, (r - 1) * r ^ t + 1 = r ^ s := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hmul : (r - 1) * r ^ s + r ^ s = r ^ s * r := by
          rcases r with _ | r'
          · omega
          · simp only [Nat.add_sub_cancel]; ring
        omega
    have := hgeom k
    omega
  have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
  have hα : 0 ≤ (a : ℝ) / (r : ℝ) ^ k := by positivity
  have hαβ : (a : ℝ) / (r : ℝ) ^ k < ((a : ℝ) + 1) / (r : ℝ) ^ k :=
    div_lt_div_of_pos_right (by linarith) hrk_pos
  have hβ : ((a : ℝ) + 1) / (r : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hrk_pos]
    have : a + 1 ≤ r ^ k := ha_lt
    exact_mod_cast this
  have hlim := tendsto_interval_freq_of_weyl (fun j => (r : ℝ) ^ j * ξ) hweyl hα hαβ hβ
  have hdiff : ((a : ℝ) + 1) / (r : ℝ) ^ k - (a : ℝ) / (r : ℝ) ^ k = 1 / (r : ℝ) ^ k := by ring
  rw [hdiff] at hlim
  refine hlim.congr fun N => ?_
  unfold blockCount
  congr 3; ext j
  simp only [Finset.mem_filter, digit_block_iff_fract_mem r hr ξ k hk w hw j]
  dsimp only [a]; rfl

/-! ### 4. Weyl block-averaging lemma (Section 6.2) -/

lemma tendsto_weyl_of_blocks (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (b : ℕ → ℕ)
    (hb_top : Tendsto b atTop atTop)
    (hblk : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      0 < b m ∧ b m < b (m + 1) ∧
      ‖(∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n) / ((b (m + 1) - b m : ℕ) : ℂ)‖ ≤ ε ∧
      ((b (m + 1) - b m : ℕ) : ℝ) / (b m : ℝ) ≤ ε) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, u n) / (N : ℂ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := hblk (ε / 4) (by positivity)
  have hmono : ∀ m : ℕ, m₀ ≤ m → b m < b (m + 1) := fun m hm => (hm₀ m hm).2.1
  have hmono_le : ∀ m₁ m₂ : ℕ, m₀ ≤ m₁ → m₁ ≤ m₂ → b m₁ ≤ b m₂ := by
    intro m₁ m₂ hm₁ hle
    induction hle with
    | refl => exact le_rfl
    | @step k hk ih => exact le_trans ih (hmono k (le_trans hm₁ hk)).le
  -- Choose N_min > max (b m₀) (4 * b m₀ / ε)
  obtain ⟨N_min, hN_min⟩ := exists_nat_gt (4 * (b m₀ : ℝ) / ε)
  refine ⟨max (b m₀ + 1) (max N_min 1), fun N hN => ?_⟩
  have hN_ge_b : b m₀ + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt_Nmin : N_min ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    positivity
  -- Find M ≥ m₀ with b M ≤ N < b (M + 1)
  have hex : ∃ m : ℕ, m₀ ≤ m ∧ N < b m := by
    obtain ⟨m, hm⟩ := (hb_top.eventually (Filter.eventually_gt_atTop N)).exists_forall_of_atTop
    exact ⟨max m m₀, le_max_right _ _, hm (max m m₀) (le_max_left _ _)⟩
  let M_succ : ℕ := Nat.find hex
  have hM_spec := Nat.find_spec hex
  have hM_gt : m₀ < M_succ := by
    by_contra hle
    have heq : Nat.find hex = m₀ := by dsimp [M_succ] at hle; omega
    rw [heq] at hM_spec
    omega
  let M : ℕ := M_succ - 1
  have hM_ge : m₀ ≤ M := by omega
  have hM_succ_eq : M + 1 = M_succ := by omega
  have hN_lt : N < b (M + 1) := hM_succ_eq ▸ hM_spec.2
  have hbM_le : b M ≤ N := by
    by_contra hlt
    push Not at hlt
    have hcontra := Nat.find_min hex (by omega : M < M_succ)
    exact hcontra ⟨hM_ge, hlt⟩
  -- Decompose ∑_{n < N} = ∑_{n < b m₀} + ∑_{m = m₀}^{M - 1} ∑_{n ∈ [b m, b (m+1))} + ∑_{n ∈ [b M, N)}
  have hdecomp : ∑ n ∈ Finset.range N, u n =
      (∑ n ∈ Finset.range (b m₀), u n) +
      (∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n) +
      (∑ n ∈ Finset.Ico (b M) N, u n) := by
    have h1 : ∑ n ∈ Finset.range N, u n =
        (∑ n ∈ Finset.range (b M), u n) + (∑ n ∈ Finset.Ico (b M) N, u n) := by
      rw [← Finset.sum_range_add_sum_Ico _ hbM_le]
    have h2 : ∀ k : ℕ, m₀ ≤ k →
        ∑ n ∈ Finset.range (b k), u n =
          (∑ n ∈ Finset.range (b m₀), u n) +
          ∑ m ∈ Finset.Ico m₀ k, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n := by
      intro k hk
      induction hk with
      | refl => simp
      | @step k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ← add_assoc, ← ih]
        rw [Finset.sum_range_add_sum_Ico _ (hmono k hk).le]
    rw [h1, h2 M hM_ge]
  -- Bound each of the 3 pieces
  have hnorm1 : ‖∑ n ∈ Finset.range (b m₀), u n‖ ≤ (b m₀ : ℝ) := by
    calc ‖∑ n ∈ Finset.range (b m₀), u n‖ ≤ ∑ n ∈ Finset.range (b m₀), ‖u n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (b m₀), (1 : ℝ) := Finset.sum_le_sum fun n _ => hu n
      _ = (b m₀ : ℝ) := by simp
  have hnorm2 : ‖∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n‖ ≤
      (ε / 4) * (N : ℝ) := by
    calc ‖∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n‖
        ≤ ∑ m ∈ Finset.Ico m₀ M, ‖∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico m₀ M, (ε / 4) * ((b (m + 1) - b m : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' : m₀ ≤ m := (Finset.mem_Ico.mp hm).1
          have hgap := (hm₀ m hm').2.2.1
          have hpos : (0 : ℝ) < ((b (m + 1) - b m : ℕ) : ℝ) := by
            have := hmono m hm'; exact_mod_cast (by omega : 0 < b (m + 1) - b m)
          rw [norm_div, Complex.norm_natCast, div_le_iff₀ hpos] at hgap
          exact hgap
      _ = (ε / 4) * ∑ m ∈ Finset.Ico m₀ M, ((b (m + 1) : ℝ) - (b m : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m hm => ?_
          have hlt := hmono m (Finset.mem_Ico.mp hm).1
          rw [Nat.cast_sub hlt.le]
      _ = (ε / 4) * ((b M : ℝ) - (b m₀ : ℝ)) := by
          congr 1
          have htel : ∀ k : ℕ, m₀ ≤ k →
              ∑ m ∈ Finset.Ico m₀ k, ((b (m + 1) : ℝ) - (b m : ℝ)) = (b k : ℝ) - (b m₀ : ℝ) := by
            intro k hk
            induction hk with
            | refl => simp
            | @step k hk ih =>
              rw [Finset.sum_Ico_succ_top hk, ih]; ring
          exact htel M hM_ge
      _ ≤ (ε / 4) * (N : ℝ) := by
          have : (b M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hbM_le
          nlinarith [Nat.cast_nonneg (α := ℝ) (b m₀)]
  have hnorm3 : ‖∑ n ∈ Finset.Ico (b M) N, u n‖ ≤ (ε / 4) * (N : ℝ) := by
    have hgap3 := (hm₀ M hM_ge).2.2.2
    have hbM_pos : (0 : ℝ) < (b M : ℝ) := by
      have : 0 < b M := (hm₀ M hM_ge).1
      positivity
    calc ‖∑ n ∈ Finset.Ico (b M) N, u n‖
        ≤ ∑ n ∈ Finset.Ico (b M) N, ‖u n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ico (b M) N, (1 : ℝ) := Finset.sum_le_sum fun n _ => hu n
      _ = ((N - b M : ℕ) : ℝ) := by simp
      _ ≤ ((b (M + 1) - b M : ℕ) : ℝ) := by exact_mod_cast (by omega : N - b M ≤ b (M + 1) - b M)
      _ ≤ (ε / 4) * (b M : ℝ) := by rwa [div_le_iff₀ hbM_pos] at hgap3
      _ ≤ (ε / 4) * (N : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hbM_le) (by positivity)
  have h1_div : (b m₀ : ℝ) / (N : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hN_pos]
    have hN_gt : 4 * (b m₀ : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN_min (by exact_mod_cast hN_gt_Nmin)
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  rw [dist_zero_right, hdecomp, norm_div, Complex.norm_natCast]
  have htot : ‖(∑ n ∈ Finset.range (b m₀), u n) +
      (∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n) +
      (∑ n ∈ Finset.Ico (b M) N, u n)‖ ≤ (b m₀ : ℝ) + (ε / 4) * (N : ℝ) + (ε / 4) * (N : ℝ) := by
    have ha := norm_add_le ((∑ n ∈ Finset.range (b m₀), u n) +
        (∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n))
      (∑ n ∈ Finset.Ico (b M) N, u n)
    have hb := norm_add_le (∑ n ∈ Finset.range (b m₀), u n)
      (∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (b m) (b (m + 1)), u n)
    linarith
  have hdiv := div_le_div_of_nonneg_right htot hN_pos.le
  have hsimp : ((b m₀ : ℝ) + (ε / 4) * (N : ℝ) + (ε / 4) * (N : ℝ)) / (N : ℝ) =
      (b m₀ : ℝ) / (N : ℝ) + ε / 4 + ε / 4 := by
    field_simp [hN_pos.ne']
  rw [hsimp] at hdiv
  linarith

end BecherBugeaud261209007
