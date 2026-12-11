module

public import Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace BecherBugeaud261209007

open Filter Topology MeasureTheory
open scoped BigOperators

/-! ### 1. Sinc function and moving-average boxcar convolution -/

/-- Normalized cardinal sine `sinc(x) = sin(π x) / (π x)` with `sinc(0) = 1`. -/
noncomputable def sinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

lemma sinc_zero : sinc 0 = 1 := by simp [sinc]

lemma abs_sinc_le_one (x : ℝ) : |sinc x| ≤ 1 := by
  unfold sinc
  split_ifs with h
  · norm_num
  · rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero h))]
    exact Real.abs_sin_le_abs

lemma abs_sinc_le_inv {x : ℝ} (hx : x ≠ 0) : |sinc x| ≤ 1 / (Real.pi * |x|) := by
  unfold sinc
  rw [if_neg hx, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

lemma integral_e_neg_Icc (a : ℝ) (ha : 0 < a) (ℓ : ℤ) :
    ∫ y in (-a)..a, e (-(ℓ : ℝ) * y) = ((2 * a * sinc (2 * a * (ℓ : ℝ)) : ℝ) : ℂ) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [e_zero, sinc_zero]
    push_cast; ring
  · have hℓR : (ℓ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hℓ
    have hc_ne : (-2 * Real.pi * Complex.I * (ℓ : ℂ)) ≠ 0 := by
      have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 : (ℓ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hℓ
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) Complex.I_ne_zero) h2
    have hfun : (fun y : ℝ => e (-(ℓ : ℝ) * y)) =
        fun y : ℝ => Complex.exp ((-2 * Real.pi * Complex.I * (ℓ : ℂ)) * (y : ℂ)) := by
      funext y; unfold e; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc_ne]
    -- Simplify `(exp(c * a) - exp(c * (-a))) / c = 2 * sin(2π a ℓ) / (2π ℓ)`
    have hnum : Complex.exp ((-2 * ↑Real.pi * Complex.I * (ℓ : ℂ)) * (a : ℂ)) -
        Complex.exp ((-2 * ↑Real.pi * Complex.I * (ℓ : ℂ)) * ((-a : ℝ) : ℂ)) =
        -2 * Complex.I * Real.sin (2 * Real.pi * a * (ℓ : ℝ)) := by
      have h1 : (-2 * ↑Real.pi * Complex.I * (ℓ : ℂ)) * (a : ℂ) =
          ↑(-(2 * Real.pi * a * (ℓ : ℝ))) * Complex.I := by push_cast; ring
      have h2 : (-2 * ↑Real.pi * Complex.I * (ℓ : ℂ)) * ((-a : ℝ) : ℂ) =
          ↑(2 * Real.pi * a * (ℓ : ℝ)) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
      ring
    rw [hnum]
    have harg : 2 * a * (ℓ : ℝ) ≠ 0 := by positivity
    unfold sinc
    rw [if_neg (mul_ne_zero (by positivity : 2 * a ≠ 0) hℓR)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hℓC : (ℓ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hℓ
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hsin_eq : Real.sin (Real.pi * (2 * a * (ℓ : ℝ))) = Real.sin (2 * Real.pi * a * (ℓ : ℝ)) := by
      congr 1; ring
    rw [hsin_eq]
    push_cast
    field_simp [hpi, hℓC, haC, Complex.I_ne_zero]

/-- Moving-average smoothing operator `(avg a f)(t) = (2a)⁻¹ ∫_{t-a}^{t+a} f(u) du`. -/
noncomputable def avg (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * a)⁻¹ * ∫ u in (t - a)..(t + a), f u

lemma avg_periodic (a : ℝ) {f : ℝ → ℝ} (hf : Function.Periodic f 1) :
    Function.Periodic (avg a f) 1 := by
  intro t
  unfold avg
  congr 1
  have h1 : t + 1 - a = (t - a) + 1 := by ring
  have h2 : t + 1 + a = (t + a) + 1 := by ring
  rw [h1, h2, ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun u _ => hf u

lemma avg_continuous (a : ℝ) {f : ℝ → ℝ} (hf : ∀ x y : ℝ, IntervalIntegrable f volume x y) :
    Continuous (avg a f) := by
  unfold avg
  have hF : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, f u) :=
    intervalIntegral.continuous_primitive (fun x y => hf x y) 0
  have heq : (fun t : ℝ => (2 * a)⁻¹ * ∫ u in (t - a)..(t + a), f u) =
      fun t : ℝ => (2 * a)⁻¹ * ((∫ u in (0 : ℝ)..(t + a), f u) - ∫ u in (0 : ℝ)..(t - a), f u) := by
    funext t; congr 1
    rw [intervalIntegral.integral_interval_sub_left (hf 0 (t + a)) (hf 0 (t - a))]
  rw [heq]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub
    (hF.comp (continuous_id.sub continuous_const)))

lemma avg_bounds {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_int : ∀ x y : ℝ, IntervalIntegrable f volume x y)
    (hf_bd : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (t : ℝ) :
    0 ≤ avg a f t ∧ avg a f t ≤ 1 := by
  unfold avg
  have hle : t - a ≤ t + a := by linarith
  have h2a : 0 < 2 * a := by positivity
  constructor
  · apply mul_nonneg (inv_nonneg.mpr h2a.le)
    exact intervalIntegral.integral_nonneg hle (fun u _ => (hf_bd u).1)
  · have hint : ∫ u in (t - a)..(t + a), f u ≤ ∫ _u in (t - a)..(t + a), (1 : ℝ) :=
      intervalIntegral.integral_mono_on hle (hf_int _ _) intervalIntegrable_const
        (fun u _ => (hf_bd u).2)
    have h1 : ∫ _u in (t - a)..(t + a), (1 : ℝ) = 2 * a := by simp; ring
    rw [h1] at hint
    calc (2 * a)⁻¹ * ∫ u in (t - a)..(t + a), f u ≤ (2 * a)⁻¹ * (2 * a) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2a.le)
      _ = 1 := inv_mul_cancel₀ h2a.ne'

lemma avg_plateau {a r : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hplat : ∀ u, distT u ≤ r → f u = 1) {t : ℝ} (ht : distT t ≤ r - a) :
    avg a f t = 1 := by
  unfold avg
  have hle : t - a ≤ t + a := by linarith
  have hcongr : ∫ u in (t - a)..(t + a), f u = ∫ _u in (t - a)..(t + a), (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    apply hplat u
    have hdu : distT u ≤ distT t + |u - t| := by
      have : u = t + (u - t) := by ring
      calc distT u = distT (t + (u - t)) := by rw [← this]
        _ ≤ distT t + distT (u - t) := distT_add_le _ _
        _ ≤ distT t + |u - t| := by linarith [distT_le_abs (u - t)]
    have habs : |u - t| ≤ a := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith
  rw [hcongr]
  have h1 : ∫ _u in (t - a)..(t + a), (1 : ℝ) = 2 * a := by simp; ring
  rw [h1, inv_mul_cancel₀ (by positivity)]

lemma avg_zero {a r : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hzero : ∀ u, r ≤ distT u → f u = 0) {t : ℝ} (ht : r + a ≤ distT t) :
    avg a f t = 0 := by
  unfold avg
  have hle : t - a ≤ t + a := by linarith
  have hcongr : ∫ u in (t - a)..(t + a), f u = ∫ _u in (t - a)..(t + a), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    apply hzero u
    have hdt : distT t ≤ distT u + |t - u| := by
      have : t = u + (t - u) := by ring
      calc distT t = distT (u + (t - u)) := by rw [← this]
        _ ≤ distT u + distT (t - u) := distT_add_le _ _
        _ ≤ distT u + |t - u| := by linarith [distT_le_abs (t - u)]
    have habs : |t - u| ≤ a := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
    linarith
  rw [hcongr]; simp

lemma fourier_avg {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_meas : Measurable f) (hf_bd : ∀ u, |f u| ≤ 1) (ℓ : ℤ) :
    ∫ t in (0 : ℝ)..1, (avg a f t : ℂ) * e (-(ℓ : ℝ) * t) =
      (sinc (2 * a * (ℓ : ℝ)) : ℂ) * ∫ t in (0 : ℝ)..1, (f t : ℂ) * e (-(ℓ : ℝ) * t) := by
  have h2a : (2 * a : ℝ) ≠ 0 := by positivity
  -- Rewrite `avg a f t` as `(2a)⁻¹ * ∫ y in (-a)..a, f (t - y)`
  have havg_eq : ∀ t : ℝ, (avg a f t : ℂ) = ((2 * a : ℝ)⁻¹ : ℂ) * ∫ y in (-a)..a, (f (t - y) : ℂ) := by
    intro t
    unfold avg
    rw [Complex.ofReal_mul, Complex.ofReal_inv, ← intervalIntegral.integral_ofReal]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (fun u => (f u : ℂ)) t (a := -a) (b := a)
    have h1 : t - a = t - a := rfl
    have h2 : t - (-a) = t + a := by ring
    rw [h2] at hsub
    exact hsub.symm
  simp_rw [havg_eq]
  have hpull : ∫ t in (0 : ℝ)..1, (((2 * a : ℝ)⁻¹ : ℂ) * ∫ y in (-a)..a, (f (t - y) : ℂ)) * e (-(ℓ : ℝ) * t) =
      ((2 * a : ℝ)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..1, ∫ y in (-a)..a, (f (t - y) : ℂ) * e (-(ℓ : ℝ) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  rw [hpull]
  -- Swap integrals via Fubini on `(Ioc 0 1) × (Ioc (-a) a)`
  have hswap : ∫ t in (0 : ℝ)..1, ∫ y in (-a)..a, (f (t - y) : ℂ) * e (-(ℓ : ℝ) * t) =
      ∫ y in (-a)..a, ∫ t in (0 : ℝ)..1, (f (t - y) : ℂ) * e (-(ℓ : ℝ) * t) := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    apply MeasureTheory.integral_integral_swap
    -- Integrability on product of two finite-measure sets
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => (f (p.1 - p.2) : ℂ) * e (-(ℓ : ℝ) * p.1))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-a) a))) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => (f (p.1 - p.2) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hf_meas.comp (measurable_fst.sub measurable_snd))
      have hm2 : Measurable (fun p : ℝ × ℝ => e (-(ℓ : ℝ) * p.1)) := by
        unfold e; fun_prop
      exact (hm1.mul hm2).aestronglyMeasurable
    refine Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
    exact hf_bd _
  rw [hswap]
  -- Inner integral over `t ∈ [0, 1]` factors out `e(-ℓ y)` by 1-periodicity
  have hinner : ∀ y : ℝ, ∫ t in (0 : ℝ)..1, (f (t - y) : ℂ) * e (-(ℓ : ℝ) * t) =
      e (-(ℓ : ℝ) * y) * ∫ t in (0 : ℝ)..1, (f t : ℂ) * e (-(ℓ : ℝ) * t) := by
    intro y
    have hfactor : ∀ t : ℝ, (f (t - y) : ℂ) * e (-(ℓ : ℝ) * t) =
        e (-(ℓ : ℝ) * y) * ((f (t - y) : ℂ) * e (-(ℓ : ℝ) * (t - y))) := by
      intro t
      have : -(ℓ : ℝ) * t = -(ℓ : ℝ) * y + -(ℓ : ℝ) * (t - y) := by ring
      conv_lhs => rw [this, e_add]
      ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ => (f u : ℂ) * e (-(ℓ : ℝ) * u)) y
      (a := (0 : ℝ)) (b := 1)
    rw [hsub]
    have hper : Function.Periodic (fun u : ℝ => (f u : ℂ) * e (-(ℓ : ℝ) * u)) 1 := by
      intro u
      dsimp only
      rw [hf_per u]
      have : -(ℓ : ℝ) * (u + 1) = -(ℓ : ℝ) * u + ((-ℓ : ℤ) : ℝ) := by push_cast; ring
      rw [this, e_add_int]
    have h1 := hper.intervalIntegral_add_eq (0 - y) 0
    simpa [sub_eq_add_neg, add_comm] using h1
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, integral_e_neg_Icc a ha ℓ]
  rw [← mul_assoc]
  congr 1
  push_cast
  have h2aC : (2 : ℂ) * (a : ℂ) ≠ 0 := by
    exact_mod_cast h2a
  rw [← mul_assoc, inv_mul_cancel₀ h2aC, one_mul]

/-- Base boxcar cutoff `K_b(t) = 1` if `distT t ≤ b`, else `0`. -/
noncomputable def K_bump (b t : ℝ) : ℝ :=
  if distT t ≤ b then 1 else 0

lemma K_bump_periodic (b : ℝ) : Function.Periodic (K_bump b) 1 := by
  intro t; simp only [K_bump]
  have : distT (t + 1) = distT t := by simpa using distT_add_int t 1
  rw [this]

lemma K_bump_measurable (b : ℝ) : Measurable (K_bump b) := by
  unfold K_bump distT
  have hfr : Measurable (Int.fract : ℝ → ℝ) := by
    change Measurable (fun x : ℝ => x - (⌊x⌋ : ℝ))
    exact measurable_id.sub ((measurable_of_countable _).comp (Monotone.measurable fun _ _ h => Int.floor_mono h))
  exact Measurable.ite (measurableSet_le (hfr.min (measurable_const.sub hfr)) measurable_const)
    measurable_const measurable_const

lemma K_bump_bounds (b t : ℝ) : 0 ≤ K_bump b t ∧ K_bump b t ≤ 1 := by
  unfold K_bump; split_ifs <;> norm_num

lemma K_bump_intervalIntegrable (b x y : ℝ) : IntervalIntegrable (K_bump b) volume x y := by
  apply MeasureTheory.IntegrableOn.intervalIntegrable
  haveI : IsFiniteMeasure (volume.restrict (Set.uIcc x y)) :=
    ⟨by rw [Measure.restrict_apply_univ, Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound (K_bump_measurable b).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]; unfold K_bump; split_ifs <;> norm_num

lemma fourier_K_bump {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) (ℓ : ℤ) :
    ∫ t in (0 : ℝ)..1, (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) =
      ((2 * b * sinc (2 * b * (ℓ : ℝ)) : ℝ) : ℂ) := by
  have hper : Function.Periodic (fun t : ℝ => (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t)) 1 := by
    intro t
    dsimp only
    rw [K_bump_periodic b t]
    have : -(ℓ : ℝ) * (t + 1) = -(ℓ : ℝ) * t + ((-ℓ : ℤ) : ℝ) := by push_cast; ring
    rw [this, e_add_int]
  -- Shift integral from `[0, 1]` to `[-1/2, 1/2]`
  have hshift : ∫ t in (0 : ℝ)..1, (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) =
      ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) := by
    have h1 := hper.intervalIntegral_add_eq (0 : ℝ) (-(1 / 2 : ℝ))
    norm_num at h1
    simpa [neg_mul] using h1
  rw [hshift]
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun t : ℝ => (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t)) volume x y := by
    intro x y
    apply MeasureTheory.IntegrableOn.intervalIntegrable
    haveI : IsFiniteMeasure (volume.restrict (Set.uIcc x y)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hm : Measurable (fun t : ℝ => (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t)) := by
      have h1 := Complex.continuous_ofReal.measurable.comp (K_bump_measurable b)
      have h2 : Measurable (fun t : ℝ => e (-(ℓ : ℝ) * t)) := by unfold e; fun_prop
      exact h1.mul h2
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
    have := K_bump_bounds b t
    rw [abs_of_nonneg this.1]; exact this.2
  -- Split `[-1/2, 1/2]` into `[-1/2, -b] + [-b, b] + [b, 1/2]`
  have hsplit : ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) =
      (∫ t in (-(1 / 2 : ℝ))..(-b), (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t)) +
      (∫ t in (-b)..b, (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t)) +
      (∫ t in b..(1 / 2 : ℝ), (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t)) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [hsplit]
  have hz1 : ∫ t in (-(1 / 2 : ℝ))..(-b), (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-(1 / 2 : ℝ)) (-b))),
        (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) = 0 := by
      have hneq : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ -b := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hneq] with t ht hne
      have habs_half : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1.le, by linarith [ht.2]⟩
      have hdt : distT t = |t| := distT_eq_abs_of_abs_le_half habs_half
      have hgt : b < distT t := by
        rw [hdt, abs_of_neg (by linarith [ht.2])]
        have : t < -b := lt_of_le_of_ne ht.2 hne
        linarith
      simp [K_bump, not_le.mpr hgt]
    rw [MeasureTheory.integral_congr_ae hae]; simp
  have hz2 : ∫ t in b..(1 / 2 : ℝ), (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc b (1 / 2 : ℝ))),
        (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) = 0 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have habs_half : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hdt : distT t = |t| := distT_eq_abs_of_abs_le_half habs_half
      have hgt : b < distT t := by rw [hdt, abs_of_pos (by linarith [ht.1])]; exact ht.1
      simp [K_bump, not_le.mpr hgt]
    rw [MeasureTheory.integral_congr_ae hae]; simp
  have hmid : ∫ t in (-b)..b, (K_bump b t : ℂ) * e (-(ℓ : ℝ) * t) =
      ∫ t in (-b)..b, e (-(ℓ : ℝ) * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hle : distT t ≤ b := le_trans (distT_le_abs t) (abs_le.mpr ht)
    simp [K_bump, hle]
  rw [hz1, hz2, zero_add, add_zero, hmid, integral_e_neg_Icc b hb0 ℓ]

/-! ### 2. The smooth cutoff bump `h_λ` and Lemma 2.1 -/

/-- The 4-fold smoothed cutoff bump `h_λ = K_λ * φ_λ^{*4}` (Lemma 2.1). -/
noncomputable def hBump (B : ℕ) (lam : ℝ) : ℝ → ℝ :=
  let a := lam / (8 * (B : ℝ))
  let b := 5 * lam / (2 * (B : ℝ))
  avg a (avg a (avg a (avg a (K_bump b))))

/-- Exact Fourier coefficients `ĥ_λ(ℓ)` (Lemma 2.1(3)). -/
noncomputable def hHat (B : ℕ) (lam : ℝ) (ℓ : ℤ) : ℝ :=
  (5 * lam / (B : ℝ)) * sinc (5 * lam * (ℓ : ℝ) / (B : ℝ)) *
    (sinc (lam * (ℓ : ℝ) / (4 * (B : ℝ)))) ^ 4

lemma hBump_periodic (B : ℕ) (lam : ℝ) : Function.Periodic (hBump B lam) 1 := by
  unfold hBump
  exact avg_periodic _ (avg_periodic _ (avg_periodic _ (avg_periodic _ (K_bump_periodic _))))

lemma hBump_continuous (B : ℕ) (lam : ℝ) : Continuous (hBump B lam) := by
  unfold hBump
  have h1 : Continuous (avg (lam / (8 * B)) (K_bump (5 * lam / (2 * B)))) :=
    avg_continuous _ (K_bump_intervalIntegrable _)
  have h2 : Continuous (avg (lam / (8 * B)) (avg (lam / (8 * B)) (K_bump (5 * lam / (2 * B))))) :=
    avg_continuous _ (fun x y => h1.intervalIntegrable x y)
  have h3 : Continuous (avg (lam / (8 * B)) (avg (lam / (8 * B)) (avg (lam / (8 * B)) (K_bump (5 * lam / (2 * B)))))) :=
    avg_continuous _ (fun x y => h2.intervalIntegrable x y)
  exact avg_continuous _ (fun x y => h3.intervalIntegrable x y)

lemma hBump_bounds {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (t : ℝ) :
    0 ≤ hBump B lam t ∧ hBump B lam t ≤ 1 := by
  have ha : 0 < lam / (8 * (B : ℝ)) := by positivity
  unfold hBump
  have h1_int := K_bump_intervalIntegrable (5 * lam / (2 * (B : ℝ)))
  have h1_c := avg_continuous (lam / (8 * (B : ℝ))) h1_int
  have h1_b := fun u => avg_bounds ha h1_int (K_bump_bounds _) u
  have h2_c := avg_continuous (lam / (8 * (B : ℝ))) (fun x y => h1_c.intervalIntegrable x y)
  have h2_b := fun u => avg_bounds ha (fun x y => h1_c.intervalIntegrable x y) h1_b u
  have h3_c := avg_continuous (lam / (8 * (B : ℝ))) (fun x y => h2_c.intervalIntegrable x y)
  have h3_b := fun u => avg_bounds ha (fun x y => h2_c.intervalIntegrable x y) h2_b u
  exact avg_bounds ha (fun x y => h3_c.intervalIntegrable x y) h3_b t

lemma hBump_eq_one {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) {t : ℝ}
    (ht : distT t ≤ 2 * lam / (B : ℝ)) : hBump B lam t = 1 := by
  have ha : 0 < lam / (8 * (B : ℝ)) := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  unfold hBump
  have hp0 : ∀ u, distT u ≤ 5 * lam / (2 * (B : ℝ)) → K_bump (5 * lam / (2 * (B : ℝ))) u = 1 :=
    fun u hu => if_pos hu
  have hp1 : ∀ u, distT u ≤ 19 * lam / (8 * (B : ℝ)) →
      avg (lam / (8 * (B : ℝ))) (K_bump (5 * lam / (2 * (B : ℝ)))) u = 1 :=
    fun u hu => avg_plateau ha hp0 (by linarith [show 5 * lam / (2 * (B : ℝ)) - lam / (8 * (B : ℝ)) = 19 * lam / (8 * (B : ℝ)) by ring])
  have hp2 : ∀ u, distT u ≤ 18 * lam / (8 * (B : ℝ)) →
      avg (lam / (8 * (B : ℝ))) (avg (lam / (8 * (B : ℝ))) (K_bump (5 * lam / (2 * (B : ℝ))))) u = 1 :=
    fun u hu => avg_plateau ha hp1 (by linarith [show 19 * lam / (8 * (B : ℝ)) - lam / (8 * (B : ℝ)) = 18 * lam / (8 * (B : ℝ)) by ring])
  have hp3 : ∀ u, distT u ≤ 17 * lam / (8 * (B : ℝ)) →
      avg (lam / (8 * (B : ℝ))) (avg (lam / (8 * (B : ℝ))) (avg (lam / (8 * (B : ℝ))) (K_bump (5 * lam / (2 * (B : ℝ)))))) u = 1 :=
    fun u hu => avg_plateau ha hp2 (by linarith [show 18 * lam / (8 * (B : ℝ)) - lam / (8 * (B : ℝ)) = 17 * lam / (8 * (B : ℝ)) by ring])
  exact avg_plateau ha hp3 (by linarith [show 17 * lam / (8 * (B : ℝ)) - lam / (8 * (B : ℝ)) = 2 * lam / (B : ℝ) by ring])

lemma hBump_eq_zero {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) {t : ℝ}
    (ht : 3 * lam / (B : ℝ) ≤ distT t) : hBump B lam t = 0 := by
  have ha : 0 < lam / (8 * (B : ℝ)) := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  unfold hBump
  -- Note: K_bump vanishes strictly above b = 5λ/(2B); wait: at exact boundary distT u = b, K_bump = 1,
  -- so for avg₁, any t with distT t ≥ b + a has distT u > b for u in the open interior (t - a, t + a),
  -- wait: let's just use `avg_zero` with `b + ε`? No, even cleaner: for `distT t ≥ 21λ/(8B)` on avg₁,
  -- `K_bump u = 0` for all `u ∈ (t - a, t + a)` (a.e. on `[t-a, t+a]`), so `avg₁ = 0` for `distT t ≥ 21λ/(8B)`!
  -- Actually let's prove `avg₁ = 0` for `21λ/(8B) ≤ distT t` directly via a.e., then `avg_zero` 3 times!
  have hz1 : ∀ u, 21 * lam / (8 * (B : ℝ)) ≤ distT u →
      avg (lam / (8 * (B : ℝ))) (K_bump (5 * lam / (2 * (B : ℝ)))) u = 0 := by
    intro u hu
    unfold avg
    have hle : u - lam / (8 * (B : ℝ)) ≤ u + lam / (8 * (B : ℝ)) := by linarith
    rw [intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ y ∂(volume.restrict (Set.Ioc (u - lam / (8 * (B : ℝ))) (u + lam / (8 * (B : ℝ))))),
        K_bump (5 * lam / (2 * (B : ℝ))) y = 0 := by
      have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ u + lam / (8 * (B : ℝ)) := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hne] with y hy hyne
      have habs : |u - y| < lam / (8 * (B : ℝ)) := by
        rw [abs_lt]
        have hy_lt : y < u + lam / (8 * (B : ℝ)) := lt_of_le_of_ne hy.2 hyne
        exact ⟨by linarith, by linarith [hy.1]⟩
      have hdu : distT u ≤ distT y + |u - y| := by
        have : u = y + (u - y) := by ring
        calc distT u = distT (y + (u - y)) := by rw [← this]
          _ ≤ distT y + distT (u - y) := distT_add_le _ _
          _ ≤ distT y + |u - y| := by linarith [distT_le_abs (u - y)]
      have hgt : 5 * lam / (2 * (B : ℝ)) < distT y := by
        have : 21 * lam / (8 * (B : ℝ)) - lam / (8 * (B : ℝ)) = 5 * lam / (2 * (B : ℝ)) := by ring
        linarith
      exact if_neg (not_le.mpr hgt)
    rw [MeasureTheory.integral_congr_ae hae]; simp
  have hz2 : ∀ u, 22 * lam / (8 * (B : ℝ)) ≤ distT u →
      avg (lam / (8 * (B : ℝ))) (avg (lam / (8 * (B : ℝ))) (K_bump (5 * lam / (2 * (B : ℝ))))) u = 0 :=
    fun u hu => avg_zero ha hz1 (by linarith [show 21 * lam / (8 * (B : ℝ)) + lam / (8 * (B : ℝ)) = 22 * lam / (8 * (B : ℝ)) by ring])
  have hz3 : ∀ u, 23 * lam / (8 * (B : ℝ)) ≤ distT u →
      avg (lam / (8 * (B : ℝ))) (avg (lam / (8 * (B : ℝ))) (avg (lam / (8 * (B : ℝ))) (K_bump (5 * lam / (2 * (B : ℝ)))))) u = 0 :=
    fun u hu => avg_zero ha hz2 (by linarith [show 22 * lam / (8 * (B : ℝ)) + lam / (8 * (B : ℝ)) = 23 * lam / (8 * (B : ℝ)) by ring])
  exact avg_zero ha hz3 (by linarith [show 23 * lam / (8 * (B : ℝ)) + lam / (8 * (B : ℝ)) = 3 * lam / (B : ℝ) by ring])

lemma fourier_hBump {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (ℓ : ℤ) :
    ∫ t in (0 : ℝ)..1, (hBump B lam t : ℂ) * e (-(ℓ : ℝ) * t) = (hHat B lam ℓ : ℂ) := by
  have ha : 0 < lam / (8 * (B : ℝ)) := by positivity
  have hb0 : 0 < 5 * lam / (2 * (B : ℝ)) := by positivity
  have hb1 : 5 * lam / (2 * (B : ℝ)) < 1 / 2 := by
    have hB' : (100 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set a := lam / (8 * (B : ℝ))
  set b := 5 * lam / (2 * (B : ℝ))
  have h1_c := avg_continuous a (K_bump_intervalIntegrable b)
  have h1_p := avg_periodic a (K_bump_periodic b)
  have h1_b : ∀ u, |avg a (K_bump b) u| ≤ 1 := fun u => by
    have h := avg_bounds ha (K_bump_intervalIntegrable b) (K_bump_bounds b) u
    rw [abs_of_nonneg h.1]; exact h.2
  have h2_c := avg_continuous a (fun x y => h1_c.intervalIntegrable x y)
  have h2_p := avg_periodic a h1_p
  have h2_b : ∀ u, |avg a (avg a (K_bump b)) u| ≤ 1 := fun u => by
    have h := avg_bounds ha (fun x y => h1_c.intervalIntegrable x y)
      (fun v => avg_bounds ha (K_bump_intervalIntegrable b) (K_bump_bounds b) v) u
    rw [abs_of_nonneg h.1]; exact h.2
  have h3_c := avg_continuous a (fun x y => h2_c.intervalIntegrable x y)
  have h3_p := avg_periodic a h2_p
  have h3_b : ∀ u, |avg a (avg a (avg a (K_bump b))) u| ≤ 1 := fun u => by
    have h := avg_bounds ha (fun x y => h2_c.intervalIntegrable x y)
      (fun v => avg_bounds ha (fun x y => h1_c.intervalIntegrable x y)
        (fun w => avg_bounds ha (K_bump_intervalIntegrable b) (K_bump_bounds b) w) v) u
    rw [abs_of_nonneg h.1]; exact h.2
  have h0_b : ∀ u, |K_bump b u| ≤ 1 := fun u => by
    have h := K_bump_bounds b u; rw [abs_of_nonneg h.1]; exact h.2
  unfold hBump
  change ∫ t in (0 : ℝ)..1, (avg a (avg a (avg a (avg a (K_bump b)))) t : ℂ) * e (-(ℓ : ℝ) * t) = _
  rw [fourier_avg ha h3_p h3_c.measurable h3_b ℓ,
      fourier_avg ha h2_p h2_c.measurable h2_b ℓ,
      fourier_avg ha h1_p h1_c.measurable h1_b ℓ,
      fourier_avg ha (K_bump_periodic b) (K_bump_measurable b) h0_b ℓ,
      fourier_K_bump hb0 hb1 ℓ]
  unfold hHat
  have ha2 : 2 * a * (ℓ : ℝ) = lam * (ℓ : ℝ) / (4 * (B : ℝ)) := by dsimp [a]; ring
  have hb2 : 2 * b * (ℓ : ℝ) = 5 * lam * (ℓ : ℝ) / (B : ℝ) := by dsimp [b]; ring
  have hb2' : 2 * b = 5 * lam / (B : ℝ) := by dsimp [b]; ring
  rw [ha2, hb2, hb2']
  push_cast; ring

/-- Envelope bound on `|hHat B lam ℓ|` (Lemma 3.1(2)). -/
lemma abs_hHat_le {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (ℓ : ℤ) :
    let Δx := lam / (B : ℝ)
    let x := |(ℓ : ℝ)| * Δx
    |hHat B lam ℓ| ≤ Δx * (if x ≤ 2 then 5 else 256 / (Real.pi ^ 5 * x ^ 5)) := by
  dsimp only
  set Δx := lam / (B : ℝ)
  set x := |(ℓ : ℝ)| * Δx
  have hΔx_pos : 0 < Δx := by positivity
  unfold hHat
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 5 * lam / (B : ℝ))]
  have h5Δ : 5 * lam / (B : ℝ) = 5 * Δx := by dsimp [Δx]; ring
  rw [h5Δ]
  split_ifs with hx
  · have h1 : |sinc (5 * lam * (ℓ : ℝ) / (B : ℝ))| ≤ 1 := abs_sinc_le_one _
    have h2 : |sinc (lam * (ℓ : ℝ) / (4 * (B : ℝ)))| ^ 4 ≤ 1 := by
      have := abs_sinc_le_one (lam * (ℓ : ℝ) / (4 * (B : ℝ)))
      exact pow_le_one₀ (abs_nonneg _) this
    calc 5 * Δx * |sinc (5 * lam * (ℓ : ℝ) / (B : ℝ))| * |sinc (lam * (ℓ : ℝ) / (4 * (B : ℝ)))| ^ 4
        ≤ 5 * Δx * 1 * 1 := by
          gcongr
      _ = Δx * 5 := by ring
  · push Not at hx
    have hx_pos : 0 < x := by linarith
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by
      intro h0; simp [x, h0] at hx; linarith
    have harg1 : 5 * lam * (ℓ : ℝ) / (B : ℝ) ≠ 0 := by
      have : 5 * lam * (ℓ : ℝ) / (B : ℝ) = 5 * Δx * (ℓ : ℝ) := by dsimp [Δx]; ring
      rw [this]; exact mul_ne_zero (by positivity) hℓ_ne
    have harg2 : lam * (ℓ : ℝ) / (4 * (B : ℝ)) ≠ 0 := by
      have : lam * (ℓ : ℝ) / (4 * (B : ℝ)) = (Δx / 4) * (ℓ : ℝ) := by dsimp [Δx]; ring
      rw [this]; exact mul_ne_zero (by positivity) hℓ_ne
    have h1 := abs_sinc_le_inv harg1
    have h2 := abs_sinc_le_inv harg2
    have habs1 : |5 * lam * (ℓ : ℝ) / (B : ℝ)| = 5 * x := by
      have : 5 * lam * (ℓ : ℝ) / (B : ℝ) = 5 * (ℓ : ℝ) * Δx := by dsimp [Δx]; ring
      rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_of_pos hΔx_pos]
      dsimp [x]; ring
    have habs2 : |lam * (ℓ : ℝ) / (4 * (B : ℝ))| = x / 4 := by
      have : lam * (ℓ : ℝ) / (4 * (B : ℝ)) = (ℓ : ℝ) * Δx / 4 := by dsimp [Δx]; ring
      rw [this, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hΔx_pos]
    rw [habs1] at h1; rw [habs2] at h2
    have h2p : |sinc (lam * (ℓ : ℝ) / (4 * (B : ℝ)))| ^ 4 ≤ (1 / (Real.pi * (x / 4))) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 4
    calc 5 * Δx * |sinc (5 * lam * (ℓ : ℝ) / (B : ℝ))| * |sinc (lam * (ℓ : ℝ) / (4 * (B : ℝ)))| ^ 4
        ≤ 5 * Δx * (1 / (Real.pi * (5 * x))) * (1 / (Real.pi * (x / 4))) ^ 4 := by
          gcongr
      _ = Δx * (256 / (Real.pi ^ 5 * x ^ 5)) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi, hx_pos.ne']
          ring

/-- Fourier inversion for `hBump B lam` (exact pointwise sum). -/
lemma hasSum_hBump {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (t : ℝ) :
    HasSum (fun ℓ : ℤ => (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * t)) (hBump B lam t : ℂ) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  -- Lift `hBump B lam` to `C(AddCircle 1, ℂ)` via `AddCircle.liftIco`
  let fC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 (fun x : ℝ => (hBump B lam x : ℂ)), by
      apply AddCircle.liftIco_zero_continuous
      · have hp := hBump_periodic B lam 0; simpa using hp.symm
      · exact (Complex.continuous_ofReal.comp (hBump_continuous B lam)).continuousOn⟩
  have hfC_apply : ∀ x : ℝ, fC (x : AddCircle (1 : ℝ)) = (hBump B lam x : ℂ) := by
    intro x
    have hmem : Int.fract x ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      rw [zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have heq : (x : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-⌊x⌋, ?_⟩
      simp only [zsmul_eq_mul, mul_one]; rw [Int.fract]; push_cast; ring
    rw [heq]
    have h1 : fC ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (hBump B lam (Int.fract x) : ℂ) := by
      change AddCircle.liftIco (1 : ℝ) 0 (fun y : ℝ => (hBump B lam y : ℂ)) ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = _
      exact AddCircle.liftIco_coe_apply hmem
    rw [h1]
    have hper : hBump B lam (Int.fract x) = hBump B lam x := by
      have h2 := (hBump_periodic B lam).int_mul (-⌊x⌋) x
      have hx : x + ((-⌊x⌋ : ℤ) : ℝ) * 1 = Int.fract x := by rw [Int.fract]; push_cast; ring
      rwa [hx] at h2
    rw [hper]
  -- Compute `fourierCoeff fC ℓ = hHat B lam ℓ`
  have hfc : ∀ ℓ : ℤ, fourierCoeff fC ℓ = (hHat B lam ℓ : ℂ) := by
    intro ℓ
    rw [fourierCoeff_eq_intervalIntegral fC ℓ 0]
    simp only [zero_add, div_one, one_smul]
    have hcongr : ∫ x in (0 : ℝ)..1, fourier (-ℓ) (x : AddCircle (1 : ℝ)) • fC (x : AddCircle (1 : ℝ)) =
        ∫ x in (0 : ℝ)..1, (hBump B lam x : ℂ) * e (-(ℓ : ℝ) * x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [smul_eq_mul, hfC_apply x, mul_comm, fourier_coe_apply]
      congr 1; unfold e; congr 1; push_cast; ring
    rw [hcongr, fourier_hBump hB hlam0 hlam1 ℓ]
  -- Show `Summable (fourierCoeff fC)`
  have hsumm : Summable (fourierCoeff fC) := by
    have hfc_eq : fourierCoeff fC = fun ℓ : ℤ => (hHat B lam ℓ : ℂ) := funext hfc
    rw [hfc_eq]
    apply Summable.of_norm
    -- Compare `|(hHat B lam ℓ : ℝ)|` with `C / |ℓ|^2`
    set Δx := lam / (B : ℝ)
    have hΔx_pos : 0 < Δx := by positivity
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hint : Summable (fun ℓ : ℤ => (1 : ℝ) / ((ℓ.natAbs : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hnat, by simpa using hnat⟩
    -- Wait: at ℓ = 0, 1/0^2 = 0, so add indicator at 0 or bound on `{ℓ | |ℓ|*Δx > 2}` (cofinite)!
    have hbig : ∀ᶠ ℓ : ℤ in cofinite,
        ‖(hHat B lam ℓ : ℂ)‖ ≤ (256 / (Real.pi ^ 5 * Δx ^ 4)) * (1 / ((ℓ.natAbs : ℝ) ^ 2)) := by
      have hfin : {ℓ : ℤ | |(ℓ : ℝ)| * Δx ≤ 2 ∨ |(ℓ : ℝ)| < 1}.Finite := by
        let M : ℤ := ⌈2 / Δx⌉ + 1
        refine ((Finset.Icc (-M) M).finite_toSet).subset ?_
        intro ℓ hℓ
        rw [Finset.mem_coe, Finset.mem_Icc]
        rcases hℓ with h1 | h1
        · have hle : |(ℓ : ℝ)| ≤ 2 / Δx := (le_div_iff₀ hΔx_pos).mpr h1
          have : |ℓ| ≤ M := by
            have hle2 : |(ℓ : ℝ)| ≤ (M : ℝ) := le_trans hle (by dsimp [M]; push_cast; linarith [Int.le_ceil (2 / Δx)])
            exact_mod_cast hle2
          exact abs_le.mp this
        · have : |ℓ| ≤ M := by
            have hle2 : |(ℓ : ℝ)| ≤ (M : ℝ) := by
              dsimp [M]; push_cast; linarith [Int.le_ceil (2 / Δx), div_pos (by norm_num : (0 : ℝ) < 2) hΔx_pos]
            exact_mod_cast hle2
          exact abs_le.mp this
      rw [Filter.eventually_cofinite]
      refine hfin.subset ?_
      intro ℓ hnot
      by_contra hok
      simp only [Set.mem_setOf_eq, not_or, not_le, not_lt] at hok
      apply hnot
      have hbd := abs_hHat_le hB hlam0 ℓ
      dsimp only at hbd
      rw [if_neg (not_le.mpr hok.1)] at hbd
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hℓ_abs : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hℓ_ge1 : (1 : ℝ) ≤ (ℓ.natAbs : ℝ) := by linarith [hok.2, hℓ_abs]
      have hpow5 : (ℓ.natAbs : ℝ) ^ 2 ≤ (ℓ.natAbs : ℝ) ^ 5 :=
        pow_le_pow_right₀ hℓ_ge1 (by norm_num)
      calc |hHat B lam ℓ| ≤ Δx * (256 / (Real.pi ^ 5 * (|(ℓ : ℝ)| * Δx) ^ 5)) := hbd
        _ = (256 / (Real.pi ^ 5 * Δx ^ 4)) * (1 / ((ℓ.natAbs : ℝ) ^ 5)) := by
            rw [hℓ_abs, mul_pow]
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hℓ0 : (ℓ.natAbs : ℝ) ≠ 0 := by linarith
            field_simp [hpi, hΔx_pos.ne', hℓ0]
        _ ≤ (256 / (Real.pi ^ 5 * Δx ^ 4)) * (1 / ((ℓ.natAbs : ℝ) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_div_le_one_div_of_le (by positivity) hpow5
    exact Summable.of_norm_bounded_eventually (hint.mul_left _) (by
      filter_upwards [hbig] with ℓ hℓ; simpa using hℓ)
  have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (t : AddCircle (1 : ℝ))
  rw [hfC_apply t] at hsum
  refine hsum.congr_fun fun ℓ => ?_
  rw [hfc ℓ, smul_eq_mul, fourier_coe_apply]
  congr 1; unfold e; congr 1; push_cast; ring

/-! ### 3. Dirichlet kernel `gDir` and pure-algebra difference bounds -/

/-- Normalized Dirichlet kernel `g(θ) = (1/B) ∑_{d < B} e(d θ)`. -/
noncomputable def gDir (B : ℕ) (θ : ℝ) : ℂ :=
  (B : ℂ)⁻¹ * ∑ d ∈ Finset.range B, e ((d : ℝ) * θ)

/-- Majorant `D(B, θ) = min(1, 1 / (2 B distT θ))`. -/
noncomputable def dirMaj (B : ℕ) (θ : ℝ) : ℝ :=
  if distT θ = 0 then 1 else min 1 (1 / (2 * (B : ℝ) * distT θ))

lemma dirMaj_nonneg (B : ℕ) (θ : ℝ) : 0 ≤ dirMaj B θ := by
  unfold dirMaj; split_ifs with h
  · norm_num
  · exact le_min (by norm_num) (div_nonneg (by norm_num) (by positivity [distT_nonneg θ]))

lemma dirMaj_le_one (B : ℕ) (θ : ℝ) : dirMaj B θ ≤ 1 := by
  unfold dirMaj; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

lemma dirMaj_add_int (B : ℕ) (θ : ℝ) (k : ℤ) : dirMaj B (θ + k) = dirMaj B θ := by
  simp [dirMaj, distT_add_int]

lemma gDir_add_int (B : ℕ) (θ : ℝ) (k : ℤ) : gDir B (θ + k) = gDir B θ := by
  unfold gDir; congr 1; refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_add]
  have : (d : ℝ) * (k : ℝ) = (((d : ℤ) * k : ℤ) : ℝ) := by push_cast; ring
  rw [this, e_add_int]

lemma norm_gDir_le_one {B : ℕ} (hB : 1 ≤ B) (θ : ℝ) : ‖gDir B θ‖ ≤ 1 := by
  unfold gDir
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  calc (B : ℝ)⁻¹ * ‖∑ d ∈ Finset.range B, e ((d : ℝ) * θ)‖
      ≤ (B : ℝ)⁻¹ * ∑ d ∈ Finset.range B, ‖e ((d : ℝ) * θ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (B : ℝ)⁻¹ * (B : ℝ) := by simp [norm_e]
    _ = 1 := inv_mul_cancel₀ hB_pos.ne'

lemma gDir_geom_formula {B : ℕ} (θ : ℝ) (hθ : e θ ≠ 1) :
    gDir B θ = (e ((B : ℝ) * θ) - 1) / ((B : ℂ) * (e θ - 1)) := by
  unfold gDir
  have hpow : ∀ d : ℕ, e ((d : ℝ) * θ) = (e θ) ^ d := by
    intro d; induction d with
    | zero => simp [e_zero]
    | succ d ih => push_cast; rw [add_mul, one_mul, e_add, ih, pow_succ]
  simp_rw [hpow]
  rw [geom_sum_eq hθ, ← hpow B, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

lemma norm_gDir_le_dirMaj {B : ℕ} (hB : 1 ≤ B) (θ : ℝ) : ‖gDir B θ‖ ≤ dirMaj B θ := by
  unfold dirMaj
  split_ifs with h0
  · exact norm_gDir_le_one hB θ
  · apply le_min (norm_gDir_le_one hB θ)
    have hdt_pos : 0 < distT θ := lt_of_le_of_ne (distT_nonneg θ) (Ne.symm h0)
    have he_ne : e θ ≠ 1 := by
      intro heq
      have := four_mul_distT_le_norm_e_sub_one θ
      rw [heq, sub_self, norm_zero] at this
      linarith
    rw [gDir_geom_formula θ he_ne, norm_div, norm_mul, Complex.norm_natCast]
    have hnum : ‖e ((B : ℝ) * θ) - 1‖ ≤ 2 := by
      calc ‖e ((B : ℝ) * θ) - 1‖ ≤ ‖e ((B : ℝ) * θ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_one]; norm_num
    have hden : 4 * (B : ℝ) * distT θ ≤ (B : ℝ) * ‖e θ - 1‖ := by
      have := four_mul_distT_le_norm_e_sub_one θ
      have hB_nn : (0 : ℝ) ≤ (B : ℝ) := by positivity
      nlinarith
    calc ‖e ((B : ℝ) * θ) - 1‖ / ((B : ℝ) * ‖e θ - 1‖)
        ≤ 2 / (4 * (B : ℝ) * distT θ) :=
          div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = 1 / (2 * (B : ℝ) * distT θ) := by ring

lemma norm_gDir_sub_one_le {B : ℕ} (hB : 1 ≤ B) (θ : ℝ) :
    ‖gDir B θ - 1‖ ≤ 2 * Real.pi * (B : ℝ) * distT θ := by
  obtain ⟨k, hk⟩ := exists_int_distT θ
  rw [show gDir B θ = gDir B (θ - k) by simpa [sub_eq_add_neg] using (gDir_add_int B θ (-k)).symm]
  unfold gDir
  have hB_ne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (B : ℂ)⁻¹ * (∑ d ∈ Finset.range B, e ((d : ℝ) * (θ - k))) - 1 =
      (B : ℂ)⁻¹ * ∑ d ∈ Finset.range B, (e ((d : ℝ) * (θ - k)) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hB_ne]
  rw [h1, norm_mul, norm_inv, Complex.norm_natCast]
  calc (B : ℝ)⁻¹ * ‖∑ d ∈ Finset.range B, (e ((d : ℝ) * (θ - k)) - 1)‖
      ≤ (B : ℝ)⁻¹ * ∑ d ∈ Finset.range B, ‖e ((d : ℝ) * (θ - k)) - 1‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (B : ℝ)⁻¹ * ∑ _d ∈ Finset.range B, (2 * Real.pi * (B : ℝ) * distT θ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_lt : (d : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_range.mp hd).le
        have hsub := norm_e_sub_le ((d : ℝ) * (θ - k)) 0
        rw [e_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hk] at hsub
        calc ‖e ((d : ℝ) * (θ - k)) - 1‖ ≤ 2 * Real.pi * ((d : ℝ) * distT θ) := hsub
          _ ≤ 2 * Real.pi * ((B : ℝ) * distT θ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_lt (distT_nonneg θ)) (by positivity)
          _ = 2 * Real.pi * (B : ℝ) * distT θ := by ring
    _ = 2 * Real.pi * (B : ℝ) * distT θ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
        field_simp [hB_pos.ne']

/-- Pure-algebra difference bound for `g(x) g(θ) - g(x + θ)` when `distT θ ≤ 1 / (4 B)`. -/
lemma norm_gDir_mul_sub_add_le {B : ℕ} (hB : 10 ≤ B) {x θ : ℝ}
    (hθ : distT θ ≤ 1 / (4 * (B : ℝ))) :
    ‖gDir B x * gDir B θ - gDir B (x + θ)‖ ≤ 8 * Real.pi * ((B : ℝ) * distT θ) * dirMaj B x := by
  have hB1 : 1 ≤ B := by omega
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  -- Split: `‖g(x) g(θ) - g(x+θ)‖ ≤ ‖g(x)‖ * ‖g(θ) - 1‖ + ‖g(x) - g(x+θ)‖`
  have htri : ‖gDir B x * gDir B θ - gDir B (x + θ)‖ ≤
      ‖gDir B x‖ * ‖gDir B θ - 1‖ + ‖gDir B x - gDir B (x + θ)‖ := by
    have heq : gDir B x * gDir B θ - gDir B (x + θ) =
        gDir B x * (gDir B θ - 1) + (gDir B x - gDir B (x + θ)) := by ring
    rw [heq]
    exact le_trans (norm_add_le _ _) (by rw [norm_mul])
  have hpart1 : ‖gDir B x‖ * ‖gDir B θ - 1‖ ≤ 2 * Real.pi * ((B : ℝ) * distT θ) * dirMaj B x := by
    calc ‖gDir B x‖ * ‖gDir B θ - 1‖
        ≤ dirMaj B x * (2 * Real.pi * (B : ℝ) * distT θ) :=
          mul_le_mul (norm_gDir_le_dirMaj hB1 x) (norm_gDir_sub_one_le hB1 θ)
            (norm_nonneg _) (dirMaj_nonneg B x)
      _ = 2 * Real.pi * ((B : ℝ) * distT θ) * dirMaj B x := by ring
  have hpart2 : ‖gDir B x - gDir B (x + θ)‖ ≤ 6 * Real.pi * ((B : ℝ) * distT θ) * dirMaj B x := by
    obtain ⟨k, hk⟩ := exists_int_distT θ
    have hshift : gDir B (x + θ) = gDir B (x + (θ - k)) := by
      have : x + θ = (x + (θ - k)) + k := by ring
      conv_lhs => rw [this, gDir_add_int]
    rw [hshift]
    set δ := θ - k
    have hδ_abs : |δ| = distT θ := hk
    by_cases hx_small : distT x < 1 / (2 * (B : ℝ))
    · -- `dirMaj B x = 1`! Bound directly term-by-term.
      have hD1 : dirMaj B x = 1 := by
        unfold dirMaj; split_ifs with h0
        · rfl
        · rw [min_eq_left]
          have hdt_pos : 0 < distT x := lt_of_le_of_ne (distT_nonneg x) (Ne.symm h0)
          rw [one_le_div (by positivity)]
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B : ℝ))).mp hx_small
          linarith
      rw [hD1, mul_one]
      unfold gDir
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      calc (B : ℝ)⁻¹ * ‖∑ d ∈ Finset.range B, (e ((d : ℝ) * x) - e ((d : ℝ) * (x + δ)))‖
          ≤ (B : ℝ)⁻¹ * ∑ d ∈ Finset.range B, ‖e ((d : ℝ) * x) - e ((d : ℝ) * (x + δ))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (B : ℝ)⁻¹ * ∑ _d ∈ Finset.range B, (2 * Real.pi * (B : ℝ) * distT θ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_le : (d : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_range.mp hd).le
            have h1 := norm_e_sub_le ((d : ℝ) * x) ((d : ℝ) * (x + δ))
            have hsub : (d : ℝ) * x - (d : ℝ) * (x + δ) = -((d : ℝ) * δ) := by ring
            rw [hsub, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), hδ_abs] at h1
            calc ‖e ((d : ℝ) * x) - e ((d : ℝ) * (x + δ))‖
                ≤ 2 * Real.pi * ((d : ℝ) * distT θ) := h1
              _ ≤ 2 * Real.pi * ((B : ℝ) * distT θ) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_le (distT_nonneg θ)) (by positivity)
              _ = 2 * Real.pi * (B : ℝ) * distT θ := by ring
        _ = 2 * Real.pi * ((B : ℝ) * distT θ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hB_pos.ne']
        _ ≤ 6 * Real.pi * ((B : ℝ) * distT θ) := by
            have hnn : 0 ≤ (B : ℝ) * distT θ := mul_nonneg hB_pos.le (distT_nonneg θ)
            nlinarith [Real.pi_pos]
    · -- `distT x ≥ 1 / (2 B)`: use geometric series formula!
      push Not at hx_small
      have hdx_pos : 0 < distT x := lt_of_lt_of_le (by positivity) hx_small
      have hdxδ_ge : distT x / 2 ≤ distT (x + δ) := by
        have htri1 : distT x ≤ distT (x + δ) + distT (-δ) := by
          have : x = (x + δ) + (-δ) := by ring
          conv_lhs => rw [this]
          exact distT_add_le _ _
        rw [distT_neg] at htri1
        have hdtδ : distT δ ≤ 1 / (4 * (B : ℝ)) := le_trans (distT_le_abs δ) (hδ_abs ▸ hθ)
        have hhalf : 1 / (4 * (B : ℝ)) = (1 / 2) * (1 / (2 * (B : ℝ))) := by ring
        linarith
      have hdxδ_pos : 0 < distT (x + δ) := by linarith
      have hex_ne : e x ≠ 1 := by
        intro heq; have := four_mul_distT_le_norm_e_sub_one x; rw [heq, sub_self, norm_zero] at this; linarith
      have hexδ_ne : e (x + δ) ≠ 1 := by
        intro heq; have := four_mul_distT_le_norm_e_sub_one (x + δ); rw [heq, sub_self, norm_zero] at this; linarith
      rw [gDir_geom_formula x hex_ne, gDir_geom_formula (x + δ) hexδ_ne]
      -- A₁/B₁ - A₂/B₂ = (A₁ - A₂)/B₁ + A₂ * (B₂ - B₁) / (B₁ * B₂)
      set A₁ : ℂ := e ((B : ℝ) * x) - 1
      set A₂ : ℂ := e ((B : ℝ) * (x + δ)) - 1
      set B₁ : ℂ := (B : ℂ) * (e x - 1)
      set B₂ : ℂ := (B : ℂ) * (e (x + δ) - 1)
      have hB₁_ne : B₁ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr hex_ne)
      have hB₂_ne : B₂ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr hexδ_ne)
      have halg : A₁ / B₁ - A₂ / B₂ = (A₁ - A₂) / B₁ + A₂ * (B₂ - B₁) / (B₁ * B₂) := by
        field_simp [hB₁_ne, hB₂_ne]; ring
      rw [halg]
      have hB₁_lo : 4 * (B : ℝ) * distT x ≤ ‖B₁‖ := by
        rw [norm_mul, Complex.norm_natCast]
        have := four_mul_distT_le_norm_e_sub_one x; nlinarith
      have hB₂_lo : 2 * (B : ℝ) * distT x ≤ ‖B₂‖ := by
        rw [norm_mul, Complex.norm_natCast]
        have := four_mul_distT_le_norm_e_sub_one (x + δ); nlinarith
      have hA₁₂ : ‖A₁ - A₂‖ ≤ 2 * Real.pi * (B : ℝ) * distT θ := by
        have : A₁ - A₂ = e ((B : ℝ) * x) - e ((B : ℝ) * (x + δ)) := by dsimp [A₁, A₂]; ring
        rw [this]
        have h1 := norm_e_sub_le ((B : ℝ) * x) ((B : ℝ) * (x + δ))
        have hsub : (B : ℝ) * x - (B : ℝ) * (x + δ) = -((B : ℝ) * δ) := by ring
        rw [hsub, abs_neg, abs_mul, abs_of_pos hB_pos, hδ_abs] at h1
        linarith
      have hA₂ : ‖A₂‖ ≤ 2 := by
        calc ‖e ((B : ℝ) * (x + δ)) - 1‖ ≤ ‖e ((B : ℝ) * (x + δ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_e, norm_one]; norm_num
      have hB₂₁ : ‖B₂ - B₁‖ ≤ 2 * Real.pi * (B : ℝ) * distT θ := by
        have : B₂ - B₁ = (B : ℂ) * (e (x + δ) - e x) := by dsimp [B₁, B₂]; ring
        rw [this, norm_mul, Complex.norm_natCast]
        have h1 := norm_e_sub_le (x + δ) x
        rw [add_sub_cancel_left, hδ_abs] at h1
        calc (B : ℝ) * ‖e (x + δ) - e x‖ ≤ (B : ℝ) * (2 * Real.pi * distT θ) :=
              mul_le_mul_of_nonneg_left h1 hB_pos.le
          _ = 2 * Real.pi * (B : ℝ) * distT θ := by ring
      have hD_eq : dirMaj B x = 1 / (2 * (B : ℝ) * distT x) := by
        unfold dirMaj; rw [if_neg hdx_pos.ne', min_eq_right]
        rw [div_le_one (by positivity)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (B : ℝ))).mp hx_small
        linarith
      rw [hD_eq]
      have ht1 : ‖(A₁ - A₂) / B₁‖ ≤ (Real.pi / 2) * (distT θ / distT x) := by
        rw [norm_div]
        calc ‖A₁ - A₂‖ / ‖B₁‖ ≤ (2 * Real.pi * (B : ℝ) * distT θ) / (4 * (B : ℝ) * distT x) :=
              div_le_div₀ (mul_nonneg (by positivity) (distT_nonneg θ)) hA₁₂ (by positivity) hB₁_lo
          _ = (Real.pi / 2) * (distT θ / distT x) := by field_simp [hB_pos.ne', hdx_pos.ne']; ring
      have ht2 : ‖A₂ * (B₂ - B₁) / (B₁ * B₂)‖ ≤ Real.pi * (distT θ / distT x) := by
        rw [norm_div, norm_mul, norm_mul]
        have hnum : ‖A₂‖ * ‖B₂ - B₁‖ ≤ 2 * (2 * Real.pi * (B : ℝ) * distT θ) :=
          mul_le_mul hA₂ hB₂₁ (norm_nonneg _) (by norm_num)
        have hden : (4 * (B : ℝ) * distT x) * (2 * (B : ℝ) * distT x) ≤ ‖B₁‖ * ‖B₂‖ :=
          mul_le_mul hB₁_lo hB₂_lo (by positivity) (norm_nonneg _)
        have hBd : (1 : ℝ) ≤ 2 * (B : ℝ) * distT x := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (B : ℝ))).mp hx_small; linarith
        calc ‖A₂‖ * ‖B₂ - B₁‖ / (‖B₁‖ * ‖B₂‖)
            ≤ (2 * (2 * Real.pi * (B : ℝ) * distT θ)) / ((4 * (B : ℝ) * distT x) * (2 * (B : ℝ) * distT x)) :=
              div_le_div₀ (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (distT_nonneg θ))) hnum (by positivity) hden
          _ = (Real.pi * (distT θ / distT x)) / (2 * (B : ℝ) * distT x) := by
              field_simp [hB_pos.ne', hdx_pos.ne']; ring
          _ ≤ (Real.pi * (distT θ / distT x)) / 1 :=
              div_le_div_of_nonneg_left (by positivity [distT_nonneg θ]) (by norm_num) hBd
          _ = Real.pi * (distT θ / distT x) := div_one _
      have hrhs : 6 * Real.pi * ((B : ℝ) * distT θ) * (1 / (2 * (B : ℝ) * distT x)) =
          3 * Real.pi * (distT θ / distT x) := by
        field_simp [hB_pos.ne', hdx_pos.ne']; ring
      rw [hrhs]
      calc ‖(A₁ - A₂) / B₁ + A₂ * (B₂ - B₁) / (B₁ * B₂)‖
          ≤ ‖(A₁ - A₂) / B₁‖ + ‖A₂ * (B₂ - B₁) / (B₁ * B₂)‖ := norm_add_le _ _
        _ ≤ (Real.pi / 2) * (distT θ / distT x) + Real.pi * (distT θ / distT x) := add_le_add ht1 ht2
        _ ≤ 3 * Real.pi * (distT θ / distT x) := by
            have : 0 ≤ Real.pi * (distT θ / distT x) := by positivity [distT_nonneg θ]
            linarith
  linarith

/-! ### 4. Weighted Wiener algebra `A_w` with `w(ℓ) = (1 + |ℓ| * Δx)^2` -/

/-- Scale-adapted polynomial weight `w(Δx, ℓ) = (1 + |ℓ| * Δx)^2`. -/
noncomputable def wWeight (Δx : ℝ) (ℓ : ℤ) : ℝ :=
  (1 + |(ℓ : ℝ)| * Δx) ^ 2

lemma wWeight_ge_one {Δx : ℝ} (hΔx : 0 ≤ Δx) (ℓ : ℤ) : 1 ≤ wWeight Δx ℓ := by
  unfold wWeight
  have : 1 ≤ 1 + |(ℓ : ℝ)| * Δx := by linarith [mul_nonneg (abs_nonneg (ℓ : ℝ)) hΔx]
  nlinarith

lemma wWeight_pos {Δx : ℝ} (hΔx : 0 ≤ Δx) (ℓ : ℤ) : 0 < wWeight Δx ℓ :=
  lt_of_lt_of_le zero_lt_one (wWeight_ge_one hΔx ℓ)

lemma wWeight_submult {Δx : ℝ} (hΔx : 0 ≤ Δx) (a b : ℤ) :
    wWeight Δx (a + b) ≤ wWeight Δx a * wWeight Δx b := by
  unfold wWeight
  rw [← mul_pow]
  have h1 : 1 + |((a + b : ℤ) : ℝ)| * Δx ≤ (1 + |(a : ℝ)| * Δx) * (1 + |(b : ℝ)| * Δx) := by
    have htri : |((a + b : ℤ) : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| := by push_cast; exact abs_add_le _ _
    have hmul : |((a + b : ℤ) : ℝ)| * Δx ≤ |(a : ℝ)| * Δx + |(b : ℝ)| * Δx := by
      have := mul_le_mul_of_nonneg_right htri hΔx; linarith
    have hab : 0 ≤ (|(a : ℝ)| * Δx) * (|(b : ℝ)| * Δx) := by positivity
    nlinarith
  have hnn : 0 ≤ 1 + |((a + b : ℤ) : ℝ)| * Δx := by linarith [mul_nonneg (abs_nonneg ((a + b : ℤ) : ℝ)) hΔx]
  exact pow_le_pow_left₀ hnn h1 2

/-- Weighted Wiener norm `‖a‖_w = ∑' ℓ, w(Δx, ℓ) * ‖a ℓ‖`. -/
noncomputable def wNorm (Δx : ℝ) (a : ℤ → ℂ) : ℝ :=
  ∑' ℓ : ℤ, wWeight Δx ℓ * ‖a ℓ‖

def wSummable (Δx : ℝ) (a : ℤ → ℂ) : Prop :=
  Summable (fun ℓ : ℤ => wWeight Δx ℓ * ‖a ℓ‖)

lemma wNorm_nonneg {Δx : ℝ} (hΔx : 0 ≤ Δx) (a : ℤ → ℂ) : 0 ≤ wNorm Δx a :=
  tsum_nonneg fun ℓ => mul_nonneg (wWeight_pos hΔx ℓ).le (norm_nonneg _)

lemma summable_norm_of_wSummable {Δx : ℝ} (hΔx : 0 ≤ Δx) {a : ℤ → ℂ} (ha : wSummable Δx a) :
    Summable (fun ℓ : ℤ => ‖a ℓ‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun ℓ => by have := wWeight_ge_one hΔx ℓ; nlinarith [norm_nonneg (a ℓ)]) ha

lemma tsum_norm_le_wNorm {Δx : ℝ} (hΔx : 0 ≤ Δx) {a : ℤ → ℂ} (ha : wSummable Δx a) :
    ∑' ℓ : ℤ, ‖a ℓ‖ ≤ wNorm Δx a :=
  Summable.tsum_le_tsum (fun ℓ => by have := wWeight_ge_one hΔx ℓ; nlinarith [norm_nonneg (a ℓ)])
    (summable_norm_of_wSummable hΔx ha) ha

/-- Instant tail bound from weighted Wiener norm (replaces C^4 IBP in Lemma 3.1(3)!). -/
lemma tail_sum_le_wNorm {Δx : ℝ} (hΔx : 0 < Δx) {a : ℤ → ℂ} (ha : wSummable Δx a)
    (L : ℕ) (hL : 1 ≤ L) :
    ∑' ℓ : ℤ, (if L < ℓ.natAbs then ‖a ℓ‖ else 0) ≤
      (1 / ((L : ℝ) * Δx) ^ 2) * wNorm Δx a := by
  unfold wNorm
  rw [← tsum_mul_left]
  have hLpos : (0 : ℝ) < (L : ℝ) * Δx := by positivity
  have hle : ∀ ℓ : ℤ, (if L < ℓ.natAbs then ‖a ℓ‖ else 0) ≤
      (1 / ((L : ℝ) * Δx) ^ 2) * (wWeight Δx ℓ * ‖a ℓ‖) := by
    intro ℓ
    split_ifs with h
    · have hℓ : (L : ℝ) * Δx ≤ 1 + |(ℓ : ℝ)| * Δx := by
        have h1 : (L : ℝ) ≤ |(ℓ : ℝ)| := by
          have habs_eq : (ℓ.natAbs : ℝ) = |(ℓ : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [← habs_eq]; exact_mod_cast h.le
        nlinarith
      have hsq : ((L : ℝ) * Δx) ^ 2 ≤ wWeight Δx ℓ := pow_le_pow_left₀ hLpos.le hℓ 2
      have h1 : 1 ≤ (1 / ((L : ℝ) * Δx) ^ 2) * wWeight Δx ℓ := by
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hsq
      calc ‖a ℓ‖ = 1 * ‖a ℓ‖ := (one_mul _).symm
        _ ≤ ((1 / ((L : ℝ) * Δx) ^ 2) * wWeight Δx ℓ) * ‖a ℓ‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = (1 / ((L : ℝ) * Δx) ^ 2) * (wWeight Δx ℓ * ‖a ℓ‖) := by ring
    · positivity [wWeight_pos hΔx.le ℓ, norm_nonneg (a ℓ)]
  have hsumm_lhs : Summable (fun ℓ : ℤ => if L < ℓ.natAbs then ‖a ℓ‖ else 0) :=
    Summable.of_nonneg_of_le (fun ℓ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl])
      hle (ha.mul_left _)
  exact Summable.tsum_le_tsum hle hsumm_lhs (ha.mul_left _)

/-- Discrete convolution on `ℤ → ℂ`. -/
noncomputable def wConv (a b : ℤ → ℂ) (ℓ : ℤ) : ℂ :=
  ∑' k : ℤ, a k * b (ℓ - k)

lemma wConv_wSummable_and_le {Δx : ℝ} (hΔx : 0 ≤ Δx) {a b : ℤ → ℂ}
    (ha : wSummable Δx a) (hb : wSummable Δx b) :
    wSummable Δx (wConv a b) ∧ wNorm Δx (wConv a b) ≤ wNorm Δx a * wNorm Δx b := by
  have hb_shift : ∀ ℓ : ℤ, Summable (fun k : ℤ => wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖) := fun ℓ =>
    hb.comp_injective (fun x y h => by omega)
  have hinner_summ : ∀ ℓ : ℤ, Summable (fun k : ℤ =>
      (wWeight Δx k * ‖a k‖) * (wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖)) := by
    intro ℓ
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg (wWeight_pos hΔx k).le (norm_nonneg _))
        (mul_nonneg (wWeight_pos hΔx (ℓ - k)).le (norm_nonneg _)))
      (fun k => mul_le_mul_of_nonneg_left
        (hb.le_tsum (ℓ - k) (fun _ _ => mul_nonneg (wWeight_pos hΔx _).le (norm_nonneg _)))
        (mul_nonneg (wWeight_pos hΔx k).le (norm_nonneg _)))
      (ha.mul_right (wNorm Δx b))
  have hpt : ∀ ℓ : ℤ, wWeight Δx ℓ * ‖wConv a b ℓ‖ ≤
      ∑' k : ℤ, (wWeight Δx k * ‖a k‖) * (wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖) := by
    intro ℓ
    unfold wConv
    have hab_k : Summable (fun k : ℤ => ‖a k * b (ℓ - k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hinner_summ ℓ)
      rw [norm_mul]
      exact mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (wWeight_ge_one hΔx k))
        (le_mul_of_one_le_left (norm_nonneg _) (wWeight_ge_one hΔx (ℓ - k))) (norm_nonneg _)
        (mul_nonneg (wWeight_pos hΔx k).le (norm_nonneg _))
    have hs1 : wWeight Δx ℓ * ‖∑' k : ℤ, a k * b (ℓ - k)‖ ≤
        wWeight Δx ℓ * ∑' k : ℤ, ‖a k * b (ℓ - k)‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hab_k) (wWeight_pos hΔx ℓ).le
    have hs2 : wWeight Δx ℓ * ∑' k : ℤ, ‖a k * b (ℓ - k)‖ =
        ∑' k : ℤ, wWeight Δx ℓ * ‖a k * b (ℓ - k)‖ := tsum_mul_left.symm
    have hs3 : ∑' k : ℤ, wWeight Δx ℓ * ‖a k * b (ℓ - k)‖ ≤
        ∑' k : ℤ, (wWeight Δx k * ‖a k‖) * (wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖) := by
      apply Summable.tsum_le_tsum _ (hab_k.mul_left _) (hinner_summ ℓ)
      intro k
      rw [norm_mul]
      have hw := wWeight_submult hΔx k (ℓ - k)
      rw [add_sub_cancel] at hw
      have hmul := mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg (a k)) (norm_nonneg (b (ℓ - k))))
      exact le_trans hmul (le_of_eq (by ring))
    exact le_trans hs1 (hs2 ▸ hs3)
  have hfin_bd : ∀ s : Finset ℤ, ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wConv a b ℓ‖ ≤ wNorm Δx a * wNorm Δx b := by
    intro s
    have hsum_k : Summable (fun k : ℤ => ∑ ℓ ∈ s, (wWeight Δx k * ‖a k‖) * (wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖)) :=
      summable_sum fun ℓ _ => hinner_summ ℓ
    calc ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wConv a b ℓ‖
        ≤ ∑ ℓ ∈ s, ∑' k : ℤ, (wWeight Δx k * ‖a k‖) * (wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖) :=
          Finset.sum_le_sum fun ℓ _ => hpt ℓ
      _ = ∑' k : ℤ, ∑ ℓ ∈ s, (wWeight Δx k * ‖a k‖) * (wWeight Δx (ℓ - k) * ‖b (ℓ - k)‖) :=
          (Summable.tsum_finsetSum fun ℓ _ => hinner_summ ℓ).symm
      _ ≤ ∑' k : ℤ, (wWeight Δx k * ‖a k‖) * wNorm Δx b := by
          apply Summable.tsum_le_tsum _ hsum_k (ha.mul_right (wNorm Δx b))
          intro k
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wWeight_pos hΔx k).le (norm_nonneg _))
          rw [← Finset.sum_image (f := fun m : ℤ => wWeight Δx m * ‖b m‖)
            (g := fun ℓ : ℤ => ℓ - k) (fun x _ y _ h => by dsimp at h; omega)]
          exact hb.sum_le_tsum (s.image (fun ℓ : ℤ => ℓ - k))
            (fun _ _ => mul_nonneg (wWeight_pos hΔx _).le (norm_nonneg _))
      _ = wNorm Δx a * wNorm Δx b := tsum_mul_right
  have hnn : ∀ ℓ : ℤ, 0 ≤ wWeight Δx ℓ * ‖wConv a b ℓ‖ :=
    fun ℓ => mul_nonneg (wWeight_pos hΔx ℓ).le (norm_nonneg _)
  exact ⟨summable_of_sum_le hnn hfin_bd, Real.tsum_le_of_sum_le hnn hfin_bd⟩

lemma hasSum_wConv {Δx : ℝ} (hΔx : 0 ≤ Δx) {a b : ℤ → ℂ}
    (ha : wSummable Δx a) (hb : wSummable Δx b) {u : ℝ} {A B : ℂ}
    (hA : HasSum (fun ℓ : ℤ => a ℓ * e ((ℓ : ℝ) * u)) A)
    (hB : HasSum (fun ℓ : ℤ => b ℓ * e ((ℓ : ℝ) * u)) B) :
    HasSum (fun ℓ : ℤ => wConv a b ℓ * e ((ℓ : ℝ) * u)) (A * B) := by
  have ha1 := summable_norm_of_wSummable hΔx ha
  have hb1 := summable_norm_of_wSummable hΔx hb
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖a p.1 * e ((p.1 : ℝ) * u)‖ * ‖b p.2 * e ((p.2 : ℝ) * u)‖) := by
    simp_rw [norm_mul, norm_e, mul_one]
    exact ha1.mul_of_nonneg hb1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℤ × ℤ => (a p.1 * e ((p.1 : ℝ) * u)) * (b p.2 * e ((p.2 : ℝ) * u))) :=
    Summable.of_norm (by simpa [norm_mul] using hprod_norm)
  have hsum_prod : ∑' p : ℤ × ℤ, (a p.1 * e ((p.1 : ℝ) * u)) * (b p.2 * e ((p.2 : ℝ) * u)) = A * B := by
    rw [hprod.tsum_prod]
    calc ∑' x : ℤ, ∑' y : ℤ, (a x * e ((x : ℝ) * u)) * (b y * e ((y : ℝ) * u))
        = ∑' x : ℤ, (a x * e ((x : ℝ) * u)) * ∑' y : ℤ, b y * e ((y : ℝ) * u) := by
          congr 1; funext x; exact tsum_mul_left
      _ = (∑' x : ℤ, a x * e ((x : ℝ) * u)) * (∑' y : ℤ, b y * e ((y : ℝ) * u)) := tsum_mul_right
      _ = A * B := by rw [hA.tsum_eq, hB.tsum_eq]
  -- Shear bijection `(k, m) ↦ (k + m, k)` so outer variable is `ℓ = k + m`
  let shear : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun p => (p.2, p.1 - p.2)
      left_inv := fun ⟨k, m⟩ => by simp
      right_inv := fun ⟨ℓ, k⟩ => by simp }
  have hsh : Summable (fun p : ℤ × ℤ =>
      (a p.2 * e ((p.2 : ℝ) * u)) * (b (p.1 - p.2) * e (((p.1 - p.2 : ℤ) : ℝ) * u))) := by
    change Summable ((fun p : ℤ × ℤ => (a p.1 * e ((p.1 : ℝ) * u)) * (b p.2 * e ((p.2 : ℝ) * u))) ∘ shear.symm)
    exact hprod.comp_injective shear.symm.injective
  have hval : ∀ p : ℤ × ℤ,
      (a p.2 * e ((p.2 : ℝ) * u)) * (b (p.1 - p.2) * e (((p.1 - p.2 : ℤ) : ℝ) * u)) =
        (a p.2 * b (p.1 - p.2)) * e ((p.1 : ℝ) * u) := by
    intro ⟨ℓ, k⟩
    have : ((k : ℝ) * u) + (((ℓ - k : ℤ) : ℝ) * u) = (ℓ : ℝ) * u := by push_cast; ring
    calc (a k * e ((k : ℝ) * u)) * (b (ℓ - k) * e (((ℓ - k : ℤ) : ℝ) * u))
        = (a k * b (ℓ - k)) * (e ((k : ℝ) * u) * e (((ℓ - k : ℤ) : ℝ) * u)) := by ring
      _ = (a k * b (ℓ - k)) * e ((ℓ : ℝ) * u) := by rw [← e_add, this]
  have hsh2 : Summable (fun p : ℤ × ℤ => (a p.2 * b (p.1 - p.2)) * e ((p.1 : ℝ) * u)) :=
    hsh.congr hval
  have hconv_summ := summable_norm_of_wSummable hΔx (wConv_wSummable_and_le hΔx ha hb).1
  have hgoal_summ : Summable (fun ℓ : ℤ => wConv a b ℓ * e ((ℓ : ℝ) * u)) :=
    Summable.of_norm (by simpa [norm_mul, norm_e] using hconv_summ)
  rw [hgoal_summ.hasSum_iff]
  calc ∑' ℓ : ℤ, wConv a b ℓ * e ((ℓ : ℝ) * u)
      = ∑' ℓ : ℤ, ∑' k : ℤ, (a k * b (ℓ - k)) * e ((ℓ : ℝ) * u) := by
        congr 1; funext ℓ; unfold wConv; rw [← tsum_mul_right]
    _ = ∑' p : ℤ × ℤ, (a p.2 * b (p.1 - p.2)) * e ((p.1 : ℝ) * u) := (hsh2.tsum_prod).symm
    _ = ∑' p : ℤ × ℤ, (a p.2 * e ((p.2 : ℝ) * u)) * (b (p.1 - p.2) * e (((p.1 - p.2 : ℤ) : ℝ) * u)) :=
        tsum_congr fun p => (hval p).symm
    _ = ∑' p : ℤ × ℤ, (a p.1 * e ((p.1 : ℝ) * u)) * (b p.2 * e ((p.2 : ℝ) * u)) :=
        Equiv.tsum_eq shear.symm (fun p : ℤ × ℤ =>
          (a p.1 * e ((p.1 : ℝ) * u)) * (b p.2 * e ((p.2 : ℝ) * u)))
    _ = A * B := hsum_prod

/-- Iterated convolution powers `a^{⋆m}` with unit `δ_0`. -/
noncomputable def wDelta0 (ℓ : ℤ) : ℂ := if ℓ = 0 then 1 else 0

noncomputable def wPow (a : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => wDelta0
  | m + 1 => wConv a (wPow a m)

lemma wDelta0_spec {Δx : ℝ} (hΔx : 0 ≤ Δx) :
    wSummable Δx wDelta0 ∧ wNorm Δx wDelta0 = 1 ∧
      ∀ u : ℝ, HasSum (fun ℓ : ℤ => wDelta0 ℓ * e ((ℓ : ℝ) * u)) 1 := by
  have hfun : (fun ℓ : ℤ => wWeight Δx ℓ * ‖wDelta0 ℓ‖) = fun ℓ => if ℓ = 0 then 1 else 0 := by
    funext ℓ; unfold wDelta0 wWeight; split_ifs with h <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · unfold wSummable; rw [hfun]; exact (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  · unfold wNorm; rw [hfun, tsum_ite_eq]
  · intro u
    have heq : (fun ℓ : ℤ => wDelta0 ℓ * e ((ℓ : ℝ) * u)) = fun ℓ => if ℓ = 0 then (1 : ℂ) else 0 := by
      funext ℓ; unfold wDelta0; split_ifs with h <;> simp [h, e_zero]
    rw [heq]; exact hasSum_ite_eq 0 (1 : ℂ)

lemma wPow_spec {Δx : ℝ} (hΔx : 0 ≤ Δx) {a : ℤ → ℂ} (ha : wSummable Δx a) (m : ℕ) :
    wSummable Δx (wPow a m) ∧ wNorm Δx (wPow a m) ≤ (wNorm Δx a) ^ m ∧
      ∀ (u : ℝ) (A : ℂ), HasSum (fun ℓ : ℤ => a ℓ * e ((ℓ : ℝ) * u)) A →
        HasSum (fun ℓ : ℤ => wPow a m ℓ * e ((ℓ : ℝ) * u)) (A ^ m) := by
  induction m with
  | zero =>
    obtain ⟨hs, hn, hev⟩ := wDelta0_spec hΔx
    exact ⟨hs, by dsimp [wPow]; rw [hn, pow_zero], fun u _ _ => by simpa [wPow, pow_zero] using hev u⟩
  | succ m ih =>
    obtain ⟨hs_m, hn_m, hev_m⟩ := ih
    obtain ⟨hs_s, hn_s⟩ := wConv_wSummable_and_le hΔx ha hs_m
    refine ⟨hs_s, ?_, fun u A hA => ?_⟩
    · calc wNorm Δx (wConv a (wPow a m))
          ≤ wNorm Δx a * wNorm Δx (wPow a m) := hn_s
        _ ≤ wNorm Δx a * (wNorm Δx a) ^ m :=
            mul_le_mul_of_nonneg_left hn_m (wNorm_nonneg hΔx a)
        _ = (wNorm Δx a) ^ (m + 1) := (pow_succ' _ m).symm
    · simpa [wPow, pow_succ'] using hasSum_wConv hΔx ha hs_m hA (hev_m u A hA)

/-- Neumann inverse `(1 - a)⁻¹ = ∑_{m ≥ 0} a^{⋆m}` in the weighted Wiener algebra. -/
noncomputable def wInvSub (a : ℤ → ℂ) (ℓ : ℤ) : ℂ :=
  ∑' m : ℕ, wPow a m ℓ

lemma wInvSub_wNorm_le {Δx : ℝ} (hΔx : 0 ≤ Δx) {a : ℤ → ℂ} (ha : wSummable Δx a)
    (hle : wNorm Δx a ≤ 1 / 2) :
    wSummable Δx (wInvSub a) ∧ wNorm Δx (wInvSub a) ≤ 2 := by
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_sum : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hpow_bd : ∀ m : ℕ, wNorm Δx (wPow a m) ≤ (1 / 2 : ℝ) ^ m := fun m =>
    le_trans (wPow_spec hΔx ha m).2.1 (pow_le_pow_left₀ (wNorm_nonneg hΔx a) hle m)
  have hpt_summ : ∀ ℓ : ℤ, Summable (fun m : ℕ => wWeight Δx ℓ * ‖wPow a m ℓ‖) := by
    intro ℓ
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (wWeight_pos hΔx ℓ).le (norm_nonneg _))
      (fun m => le_trans ((wPow_spec hΔx ha m).1.le_tsum ℓ
        (fun _ _ => mul_nonneg (wWeight_pos hΔx _).le (norm_nonneg _))) (hpow_bd m)) hgeom
  have hpt_bd : ∀ ℓ : ℤ, wWeight Δx ℓ * ‖wInvSub a ℓ‖ ≤ ∑' m : ℕ, wWeight Δx ℓ * ‖wPow a m ℓ‖ := by
    intro ℓ
    unfold wInvSub
    have hm_summ : Summable (fun m : ℕ => ‖wPow a m ℓ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => le_mul_of_one_le_left (norm_nonneg _) (wWeight_ge_one hΔx ℓ)) (hpt_summ ℓ)
    calc wWeight Δx ℓ * ‖∑' m : ℕ, wPow a m ℓ‖
        ≤ wWeight Δx ℓ * ∑' m : ℕ, ‖wPow a m ℓ‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hm_summ) (wWeight_pos hΔx ℓ).le
      _ = ∑' m : ℕ, wWeight Δx ℓ * ‖wPow a m ℓ‖ := tsum_mul_left.symm
  have hfin_bd : ∀ s : Finset ℤ, ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wInvSub a ℓ‖ ≤ 2 := by
    intro s
    have hsum_m : Summable (fun m : ℕ => ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wPow a m ℓ‖) :=
      summable_sum fun ℓ _ => hpt_summ ℓ
    calc ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wInvSub a ℓ‖
        ≤ ∑ ℓ ∈ s, ∑' m : ℕ, wWeight Δx ℓ * ‖wPow a m ℓ‖ := Finset.sum_le_sum fun ℓ _ => hpt_bd ℓ
      _ = ∑' m : ℕ, ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wPow a m ℓ‖ :=
          (Summable.tsum_finsetSum fun ℓ _ => hpt_summ ℓ).symm
      _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
          apply Summable.tsum_le_tsum _ hsum_m hgeom
          intro m
          exact le_trans ((wPow_spec hΔx ha m).1.sum_le_tsum s
            (fun _ _ => mul_nonneg (wWeight_pos hΔx _).le (norm_nonneg _))) (hpow_bd m)
      _ = 2 := hgeom_sum
  have hnn : ∀ ℓ : ℤ, 0 ≤ wWeight Δx ℓ * ‖wInvSub a ℓ‖ :=
    fun ℓ => mul_nonneg (wWeight_pos hΔx ℓ).le (norm_nonneg _)
  exact ⟨summable_of_sum_le hnn hfin_bd, Real.tsum_le_of_sum_le hnn hfin_bd⟩

lemma wInvSub_hasSum {Δx : ℝ} (hΔx : 0 ≤ Δx) {a : ℤ → ℂ} (ha : wSummable Δx a)
    (hle : wNorm Δx a ≤ 1 / 2) (u : ℝ) (A : ℂ)
    (hA : HasSum (fun ℓ : ℤ => a ℓ * e ((ℓ : ℝ) * u)) A) :
    HasSum (fun ℓ : ℤ => wInvSub a ℓ * e ((ℓ : ℝ) * u)) ((1 - A)⁻¹) := by
  have hw_summ : wSummable Δx (wInvSub a) := (wInvSub_wNorm_le hΔx ha hle).1
  have hgeom : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_sum : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hpow_bd : ∀ m : ℕ, wNorm Δx (wPow a m) ≤ (1 / 2 : ℝ) ^ m := fun m =>
    le_trans (wPow_spec hΔx ha m).2.1 (pow_le_pow_left₀ (wNorm_nonneg hΔx a) hle m)
  have hA_norm : ‖A‖ ≤ 1 / 2 := by
    have ha1 := summable_norm_of_wSummable hΔx ha
    have hle1 : ‖A‖ ≤ ∑' ℓ : ℤ, ‖a ℓ‖ := by
      rw [← hA.tsum_eq]
      calc ‖∑' ℓ : ℤ, a ℓ * e ((ℓ : ℝ) * u)‖
          ≤ ∑' ℓ : ℤ, ‖a ℓ * e ((ℓ : ℝ) * u)‖ := norm_tsum_le_tsum_norm (by simpa [norm_mul, norm_e] using ha1)
        _ = ∑' ℓ : ℤ, ‖a ℓ‖ := by simp_rw [norm_mul, norm_e, mul_one]
    exact le_trans hle1 (le_trans (tsum_norm_le_wNorm hΔx ha) hle)
  have hgeomA : HasSum (fun m : ℕ => A ^ m) ((1 - A)⁻¹) :=
    hasSum_geometric_of_norm_lt_one (by linarith)
  have hgoal_summ : Summable (fun ℓ : ℤ => wInvSub a ℓ * e ((ℓ : ℝ) * u)) :=
    Summable.of_norm (by simpa [norm_mul, norm_e] using summable_norm_of_wSummable hΔx hw_summ)
  rw [hgoal_summ.hasSum_iff]
  have hm_summ_norm : ∀ ℓ : ℤ, Summable (fun m : ℕ => ‖wPow a m ℓ‖) := fun ℓ =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m =>
      le_trans (le_mul_of_one_le_left (norm_nonneg _) (wWeight_ge_one hΔx ℓ))
        (le_trans ((wPow_spec hΔx ha m).1.le_tsum ℓ
          (fun _ _ => mul_nonneg (wWeight_pos hΔx _).le (norm_nonneg _))) (hpow_bd m))) hgeom
  -- For every `N`, `‖(∑' ℓ, wInvSub a ℓ * e(ℓ u)) - ∑ m ∈ range N, A^m‖ ≤ 2 * (1/2)^N`!
  have hN_bd : ∀ N : ℕ, ‖(∑' ℓ : ℤ, wInvSub a ℓ * e ((ℓ : ℝ) * u)) - ∑ m ∈ Finset.range N, A ^ m‖ ≤
      2 * (1 / 2 : ℝ) ^ N := by
    intro N
    have hpow_summ_ℓ : ∀ m : ℕ, Summable (fun ℓ : ℤ => wPow a m ℓ * e ((ℓ : ℝ) * u)) := fun m =>
      Summable.of_norm (by simpa [norm_mul, norm_e] using summable_norm_of_wSummable hΔx (wPow_spec hΔx ha m).1)
    have hpart_sum : ∑ m ∈ Finset.range N, A ^ m =
        ∑' ℓ : ℤ, ∑ m ∈ Finset.range N, wPow a m ℓ * e ((ℓ : ℝ) * u) := by
      rw [Summable.tsum_finsetSum (fun m _ => hpow_summ_ℓ m)]
      refine Finset.sum_congr rfl fun m _ => ((wPow_spec hΔx ha m).2.2 u A hA).tsum_eq.symm
    have hfin_summ : Summable (fun ℓ : ℤ => ∑ m ∈ Finset.range N, wPow a m ℓ * e ((ℓ : ℝ) * u)) :=
      summable_sum fun m _ => hpow_summ_ℓ m
    rw [hpart_sum, ← hgoal_summ.tsum_sub hfin_summ]
    have htail_eq : ∀ ℓ : ℤ, wInvSub a ℓ * e ((ℓ : ℝ) * u) - ∑ m ∈ Finset.range N, wPow a m ℓ * e ((ℓ : ℝ) * u) =
        (∑' k : ℕ, wPow a (k + N) ℓ) * e ((ℓ : ℝ) * u) := by
      intro ℓ
      rw [← Finset.sum_mul, ← sub_mul]
      congr 1
      unfold wInvSub
      have hsp := (Summable.of_norm (hm_summ_norm ℓ)).sum_add_tsum_nat_add N
      exact sub_eq_of_eq_add' hsp.symm
    simp_rw [htail_eq]
    have htail_norm_le : ∀ ℓ : ℤ, ‖(∑' k : ℕ, wPow a (k + N) ℓ) * e ((ℓ : ℝ) * u)‖ ≤
        ∑' k : ℕ, ‖wPow a (k + N) ℓ‖ := by
      intro ℓ
      rw [norm_mul, norm_e, mul_one]
      have hk_summ : Summable (fun k : ℕ => ‖wPow a (k + N) ℓ‖) :=
        (hm_summ_norm ℓ).comp_injective (add_left_injective N)
      exact norm_tsum_le_tsum_norm hk_summ
    have hfin_tail : ∀ s : Finset ℤ, ∑ ℓ ∈ s, ‖(∑' k : ℕ, wPow a (k + N) ℓ) * e ((ℓ : ℝ) * u)‖ ≤
        2 * (1 / 2 : ℝ) ^ N := by
      intro s
      have hk_s : ∀ ℓ : ℤ, Summable (fun k : ℕ => ‖wPow a (k + N) ℓ‖) :=
        fun ℓ => (hm_summ_norm ℓ).comp_injective (add_left_injective N)
      have hgeom_shift : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N)) :=
        hgeom.comp_injective (add_left_injective N)
      have hgeom_shift_eq : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) = 2 * (1 / 2 : ℝ) ^ N := by
        simp_rw [pow_add, tsum_mul_right, hgeom_sum]
      calc ∑ ℓ ∈ s, ‖(∑' k : ℕ, wPow a (k + N) ℓ) * e ((ℓ : ℝ) * u)‖
          ≤ ∑ ℓ ∈ s, ∑' k : ℕ, ‖wPow a (k + N) ℓ‖ := Finset.sum_le_sum fun ℓ _ => htail_norm_le ℓ
        _ = ∑' k : ℕ, ∑ ℓ ∈ s, ‖wPow a (k + N) ℓ‖ := (Summable.tsum_finsetSum fun ℓ _ => hk_s ℓ).symm
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) := by
            apply Summable.tsum_le_tsum _ (summable_sum fun ℓ _ => hk_s ℓ) hgeom_shift
            intro k
            have h1 : ∑ ℓ ∈ s, ‖wPow a (k + N) ℓ‖ ≤ ∑ ℓ ∈ s, wWeight Δx ℓ * ‖wPow a (k + N) ℓ‖ :=
              Finset.sum_le_sum fun ℓ _ => le_mul_of_one_le_left (norm_nonneg _) (wWeight_ge_one hΔx ℓ)
            exact le_trans h1 (le_trans ((wPow_spec hΔx ha (k + N)).1.sum_le_tsum s
              (fun _ _ => mul_nonneg (wWeight_pos hΔx _).le (norm_nonneg _))) (hpow_bd (k + N)))
        _ = 2 * (1 / 2 : ℝ) ^ N := hgeom_shift_eq
    have htail_summ : Summable (fun ℓ : ℤ => ‖(∑' k : ℕ, wPow a (k + N) ℓ) * e ((ℓ : ℝ) * u)‖) :=
      summable_of_sum_le (fun _ => norm_nonneg _) hfin_tail
    exact le_trans (norm_tsum_le_tsum_norm htail_summ) (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin_tail)
  -- Take `N → ∞`: `∑_{m < N} A^m → (1 - A)⁻¹` and `2 * (1/2)^N → 0`
  have hlim_lhs : Tendsto (fun N : ℕ => ‖(∑' ℓ : ℤ, wInvSub a ℓ * e ((ℓ : ℝ) * u)) - ∑ m ∈ Finset.range N, A ^ m‖)
      atTop (nhds ‖(∑' ℓ : ℤ, wInvSub a ℓ * e ((ℓ : ℝ) * u)) - (1 - A)⁻¹‖) :=
    (tendsto_const_nhds.sub hgeomA.tendsto_sum_nat).norm
  have hlim_rhs : Tendsto (fun N : ℕ => 2 * (1 / 2 : ℝ) ^ N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have hle0 : ‖(∑' ℓ : ℤ, wInvSub a ℓ * e ((ℓ : ℝ) * u)) - (1 - A)⁻¹‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hN_bd)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

lemma wInvSub_spec {Δx : ℝ} (hΔx : 0 ≤ Δx) {a : ℤ → ℂ} (ha : wSummable Δx a)
    (hle : wNorm Δx a ≤ 1 / 2) :
    wSummable Δx (wInvSub a) ∧ wNorm Δx (wInvSub a) ≤ 2 ∧
      ∀ (u : ℝ) (A : ℂ), HasSum (fun ℓ : ℤ => a ℓ * e ((ℓ : ℝ) * u)) A →
        HasSum (fun ℓ : ℤ => wInvSub a ℓ * e ((ℓ : ℝ) * u)) ((1 - A)⁻¹) :=
  let h := wInvSub_wNorm_le hΔx ha hle
  ⟨h.1, h.2, fun u A hA => wInvSub_hasSum hΔx ha hle u A hA⟩

/-! ### 5. Unified Riemann-sum bound & Lemma 3.1 (scale-invariant weighted Wiener contraction) -/

lemma finset_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  linarith [Finset.sum_nonneg hf]

/-- Riemann-sum bound on a single unit interval `I_m`: for `0 < Δx ≤ 1 / B`,
`∑_{y_ℓ ∈ [-1/2, 1/2)} Δx * dirMaj B y_ℓ ≤ (4 + log B) / B`. -/
lemma unit_interval_dirMaj_sum {B : ℕ} (hB : 10 ≤ B) {Δx : ℝ} (hΔx0 : 0 < Δx)
    (hΔx1 : Δx ≤ 1 / (B : ℝ)) (shift : ℝ) :
    let S : Set ℤ := {ℓ : ℤ | -(1 / 2 : ℝ) ≤ shift + (ℓ : ℝ) * Δx ∧ shift + (ℓ : ℝ) * Δx < 1 / 2}
    S.Finite ∧ ∑' ℓ : ℤ, (if ℓ ∈ S then Δx * dirMaj B (shift + (ℓ : ℝ) * Δx) else 0) ≤
      (4 + Real.log (B : ℝ)) / (B : ℝ) := by
  dsimp only
  set S : Set ℤ := {ℓ : ℤ | -(1 / 2 : ℝ) ≤ shift + (ℓ : ℝ) * Δx ∧ shift + (ℓ : ℝ) * Δx < 1 / 2}
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  -- S is finite (bounded interval of integers)
  have hS_fin : S.Finite := by
    let lo : ℤ := ⌊(-(1 / 2 : ℝ) - shift) / Δx⌋
    let hi : ℤ := ⌈((1 / 2 : ℝ) - shift) / Δx⌉
    refine ((Finset.Icc lo hi).finite_toSet).subset ?_
    intro ℓ hℓ
    rw [Finset.mem_coe, Finset.mem_Icc]
    have h1 : (-(1 / 2 : ℝ) - shift) / Δx ≤ (ℓ : ℝ) := (div_le_iff₀ hΔx0).mpr (by linarith [hℓ.1])
    have h2 : (ℓ : ℝ) ≤ ((1 / 2 : ℝ) - shift) / Δx := (le_div_iff₀ hΔx0).mpr (by linarith [hℓ.2])
    exact ⟨by exact_mod_cast le_trans (Int.floor_le _) h1,
      by exact_mod_cast le_trans h2 (Int.le_ceil _)⟩
  refine ⟨hS_fin, ?_⟩
  let SF : Finset ℤ := hS_fin.toFinset
  have htsum_eq : ∑' ℓ : ℤ, (if ℓ ∈ S then Δx * dirMaj B (shift + (ℓ : ℝ) * Δx) else 0) =
      ∑ ℓ ∈ SF, Δx * dirMaj B (shift + (ℓ : ℝ) * Δx) := by
    rw [tsum_eq_sum (s := SF)]
    · refine Finset.sum_congr rfl fun ℓ hℓ => if_pos (hS_fin.mem_toFinset.mp hℓ)
    · intro ℓ hℓ; exact if_neg (fun h => hℓ (hS_fin.mem_toFinset.mpr h))
  rw [htsum_eq]
  -- Partition SF into center `|y| ≤ 1/B`, right `(1/B, 1/2)`, and left `[-1/2, -1/B)`
  let y : ℤ → ℝ := fun ℓ => shift + (ℓ : ℝ) * Δx
  let SF_mid := SF.filter (fun ℓ => |y ℓ| ≤ 1 / (B : ℝ))
  let SF_pos := SF.filter (fun ℓ => 1 / (B : ℝ) < y ℓ)
  let SF_neg := SF.filter (fun ℓ => y ℓ < -(1 / (B : ℝ)))
  have hpart : ∑ ℓ ∈ SF, Δx * dirMaj B (y ℓ) ≤
      (∑ ℓ ∈ SF_mid, Δx * dirMaj B (y ℓ)) +
      (∑ ℓ ∈ SF_pos, Δx * dirMaj B (y ℓ)) +
      (∑ ℓ ∈ SF_neg, Δx * dirMaj B (y ℓ)) := by
    have hsub : SF ⊆ SF_mid ∪ (SF_pos ∪ SF_neg) := by
      intro ℓ hℓ
      simp only [SF_mid, SF_pos, SF_neg, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : |y ℓ| ≤ 1 / (B : ℝ)
      · exact Or.inl ⟨hℓ, h1⟩
      · right; rw [not_le, lt_abs] at h1
        rcases h1 with hpos | hneg
        · exact Or.inl ⟨hℓ, hpos⟩
        · exact Or.inr ⟨hℓ, by linarith⟩
    have hnn : ∀ ℓ ∈ SF_mid ∪ (SF_pos ∪ SF_neg), 0 ≤ Δx * dirMaj B (y ℓ) :=
      fun ℓ _ => mul_nonneg hΔx0.le (dirMaj_nonneg B _)
    calc ∑ ℓ ∈ SF, Δx * dirMaj B (y ℓ)
        ≤ ∑ ℓ ∈ SF_mid ∪ (SF_pos ∪ SF_neg), Δx * dirMaj B (y ℓ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ h _ => hnn ℓ h)
      _ ≤ (∑ ℓ ∈ SF_mid, Δx * dirMaj B (y ℓ)) + ∑ ℓ ∈ SF_pos ∪ SF_neg, Δx * dirMaj B (y ℓ) :=
          finset_sum_union_le (fun ℓ _ => mul_nonneg hΔx0.le (dirMaj_nonneg B _))
      _ ≤ (∑ ℓ ∈ SF_mid, Δx * dirMaj B (y ℓ)) +
          ((∑ ℓ ∈ SF_pos, Δx * dirMaj B (y ℓ)) + ∑ ℓ ∈ SF_neg, Δx * dirMaj B (y ℓ)) := by
          gcongr; exact finset_sum_union_le (fun ℓ _ => mul_nonneg hΔx0.le (dirMaj_nonneg B _))
      _ = _ := by ring
  -- 1. Center bound: at most `2 / (B * Δx) + 1` points, contributing `≤ 3 / B`
  have hmid_bd : ∑ ℓ ∈ SF_mid, Δx * dirMaj B (y ℓ) ≤ 3 / (B : ℝ) := by
    have hcard_le : (SF_mid.card : ℝ) * Δx ≤ 3 / (B : ℝ) := by
      by_cases hemp : SF_mid.Nonempty
      · obtain ⟨ℓ_min, hmin_mem, hmin_le⟩ := Finset.exists_min_image SF_mid id hemp
        obtain ⟨ℓ_max, hmax_mem, hmax_ge⟩ := Finset.exists_max_image SF_mid id hemp
        have hsub_icc : SF_mid ⊆ Finset.Icc ℓ_min ℓ_max := fun ℓ hℓ =>
          Finset.mem_Icc.mpr ⟨hmin_le ℓ hℓ, hmax_ge ℓ hℓ⟩
        have hcard_icc : (SF_mid.card : ℝ) ≤ ((ℓ_max - ℓ_min : ℤ) : ℝ) + 1 := by
          have h1 : SF_mid.card ≤ (Finset.Icc ℓ_min ℓ_max).card := Finset.card_le_card hsub_icc
          have h2 : ((Finset.Icc ℓ_min ℓ_max).card : ℤ) = ℓ_max + 1 - ℓ_min := by
            rw [Int.card_Icc]; have : ℓ_min ≤ ℓ_max := hmin_le ℓ_max hmax_mem; omega
          have h3 : (SF_mid.card : ℤ) ≤ ℓ_max + 1 - ℓ_min := by omega
          exact_mod_cast (by omega : (SF_mid.card : ℤ) ≤ (ℓ_max - ℓ_min) + 1)
        have hspan : ((ℓ_max - ℓ_min : ℤ) : ℝ) * Δx ≤ 2 / (B : ℝ) := by
          have ha := abs_le.mp (Finset.mem_filter.mp hmin_mem).2
          have hb := abs_le.mp (Finset.mem_filter.mp hmax_mem).2
          have hdiff : ((ℓ_max - ℓ_min : ℤ) : ℝ) * Δx = y ℓ_max - y ℓ_min := by
            dsimp [y]; push_cast; ring
          have h2B : 1 / (B : ℝ) - -(1 / (B : ℝ)) = 2 / (B : ℝ) := by ring
          rw [hdiff]; linarith
        have h3B : 2 / (B : ℝ) + 1 / (B : ℝ) = 3 / (B : ℝ) := by ring
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp; positivity
    calc ∑ ℓ ∈ SF_mid, Δx * dirMaj B (y ℓ)
        ≤ ∑ _ℓ ∈ SF_mid, Δx := Finset.sum_le_sum fun ℓ _ => by
          have := dirMaj_le_one B (y ℓ); nlinarith
      _ = (SF_mid.card : ℝ) * Δx := by simp [nsmul_eq_mul]
      _ ≤ 3 / (B : ℝ) := hcard_le
  -- 2. Helper for one-sided monotonic integral bound on `(1/B, 1/2]`
  have hside_bd : ∀ (T : Finset ℤ) (z : ℤ → ℝ),
      (∀ ℓ ∈ T, 1 / (B : ℝ) < z ℓ ∧ z ℓ ≤ 1 / 2) →
      (∀ ℓ₁ ∈ T, ∀ ℓ₂ ∈ T, ℓ₁ < ℓ₂ → z ℓ₁ + Δx ≤ z ℓ₂) →
      ∑ ℓ ∈ T, Δx * (1 / (2 * (B : ℝ) * z ℓ)) ≤ (1 / 2 + Real.log (B : ℝ) / 2) / (B : ℝ) := by
    intro T z hz_rng hz_step
    by_cases hemp : T.Nonempty
    · obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_min⟩ := Finset.exists_min_image T id hemp
      rw [← Finset.add_sum_erase T _ hℓ₀_mem]
      -- First term `ℓ₀` contributes `≤ Δx / 2 ≤ 1 / (2 B)`
      have hfirst : Δx * (1 / (2 * (B : ℝ) * z ℓ₀)) ≤ 1 / (2 * (B : ℝ)) := by
        have hz0 := (hz_rng ℓ₀ hℓ₀_mem).1
        have h1 : 2 ≤ 2 * (B : ℝ) * z ℓ₀ := by
          have := (div_lt_iff₀ hB_pos).mp hz0; linarith
        have h2 : 1 / (2 * (B : ℝ) * z ℓ₀) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h1
        calc Δx * (1 / (2 * (B : ℝ) * z ℓ₀)) ≤ (1 / (B : ℝ)) * (1 / 2) :=
              mul_le_mul hΔx1 h2 (by positivity) (by positivity)
          _ = 1 / (2 * (B : ℝ)) := by ring
      -- Remaining terms `ℓ ∈ T.erase ℓ₀` satisfy `z ℓ - Δx ≥ 1 / B`, and intervals `[z ℓ - Δx, z ℓ]` are disjoint!
      -- Even simpler: order `T.erase ℓ₀`? Wait: for each `ℓ ∈ T.erase ℓ₀`, `ℓ₀ < ℓ`, so `1/B < z ℓ₀ ≤ z ℓ - Δx`,
      -- and by `log (z ℓ) - log (z ℓ - Δx) ≥ Δx / z ℓ` (using `log(1 + u) ≥ u / (1 + u)`!),
      -- Wait: `1 - (z ℓ - Δx) / z ℓ = Δx / z ℓ ≤ log (z ℓ / (z ℓ - Δx)) = log (z ℓ) - log (z ℓ - Δx)`!!
      -- AND since `z ℓ - Δx ≥ z ℓ_prev`, the sum TELESCOPES cleanly by sorting `T` into a monotone list/equiv!!
      let k := T.card
      let eT : Fin k ≃o T := (T.orderIsoOfFin rfl)
      -- Let's telescope `∑_{i=1}^{k-1} Δx / z(eT i) ≤ ∑_{i=1}^{k-1} (log (z(eT i)) - log (z(eT (i-1)))) = log(z(last)) - log(z(first))`!
      have htel : ∑ ℓ ∈ T.erase ℓ₀, Δx * (1 / (2 * (B : ℝ) * z ℓ)) ≤
          Real.log (B : ℝ) / (2 * (B : ℝ)) := by
        -- Prove for any `n : ℕ` and `f : Fin (n + 1) → ℝ` with `1/B < f 0`, `f (last) ≤ 1/2`, `f i + Δx ≤ f (i+1)`:
        have hchain : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
            1 / (B : ℝ) < f 0 → f (Fin.last n) ≤ 1 / 2 →
            (∀ i : Fin n, f (Fin.castSucc i) + Δx ≤ f (Fin.succ i)) →
            ∑ i : Fin n, Δx / f (Fin.succ i) ≤ Real.log (B : ℝ) := by
          intro n f hf0 hflast hfstep
          have hf_mono : ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j := by
            intro i j hij
            have hstep' : ∀ m : ℕ, (hm : m + 1 < n + 1) → f ⟨m, by omega⟩ ≤ f ⟨m + 1, hm⟩ := by
              intro m hm
              have := hfstep ⟨m, by omega⟩
              dsimp at this; linarith
            -- Induct on j.1 - i.1
            have hind : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < n + 1), f ⟨a, by omega⟩ ≤ f ⟨a + d, ha⟩ := by
              intro d; induction d with
              | zero => intro a ha; exact le_rfl
              | succ d ih =>
                intro a ha
                exact le_trans (ih a (by omega)) (hstep' (a + d) ha)
            have h := hind (j.1 - i.1) i.1 (by have := j.2; omega)
            have heq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin (n + 1)) = j := by
              apply Fin.ext; dsimp; omega
            rw [heq] at h; exact h
          have hf_pos : ∀ i : Fin (n + 1), 0 < f i := fun i =>
            lt_of_lt_of_le (lt_trans (by positivity) hf0) (hf_mono 0 i (Fin.zero_le i))
          have hterm : ∀ i : Fin n, Δx / f (Fin.succ i) ≤
              Real.log (f (Fin.succ i)) - Real.log (f (Fin.castSucc i)) := by
            intro i
            have ha_pos := hf_pos (Fin.castSucc i)
            have hb_pos := hf_pos (Fin.succ i)
            -- `1 - a / b ≤ log (b / a)` from `Real.one_sub_inv_le_log_of_pos` applied to `b / a > 0`!
            have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
            rw [inv_div, Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
            have h1 : Δx / f (Fin.succ i) ≤ 1 - f (Fin.castSucc i) / f (Fin.succ i) := by
              rw [one_sub_div hb_pos.ne']
              exact div_le_div_of_nonneg_right (by linarith [hfstep i]) hb_pos.le
            linarith
          have hfin_tel : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
              ∑ i : Fin m, (g (Fin.succ i) - g (Fin.castSucc i)) = g (Fin.last m) - g 0 := by
            intro m; induction m with
            | zero => intro g; simp
            | succ m ih =>
              intro g
              rw [Fin.sum_univ_castSucc]
              simp_rw [Fin.succ_castSucc]
              rw [ih (fun i => g (Fin.castSucc i))]
              simp [Fin.last]
          calc ∑ i : Fin n, Δx / f (Fin.succ i)
              ≤ ∑ i : Fin n, (Real.log (f (Fin.succ i)) - Real.log (f (Fin.castSucc i))) :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = Real.log (f (Fin.last n)) - Real.log (f 0) := hfin_tel n (fun i => Real.log (f i))
            _ ≤ Real.log (1 / 2) - Real.log (1 / (B : ℝ)) := by
                have h1 := Real.log_le_log (hf_pos (Fin.last n)) hflast
                have h2 := Real.log_le_log (by positivity) hf0.le
                linarith
            _ ≤ Real.log (B : ℝ) := by
                rw [one_div, one_div, Real.log_inv, Real.log_inv]
                have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
                linarith
        have hk_pos : 1 ≤ k := Finset.card_pos.mpr hemp
        let n := k - 1
        have hk_eq : n + 1 = k := by omega
        let eT' : Fin (n + 1) ≃o T := (Fin.castOrderIso hk_eq).trans eT
        have he0 : (eT' 0).1 = ℓ₀ := by
          apply le_antisymm
          · let hidx := eT'.symm ⟨ℓ₀, hℓ₀_mem⟩
            have hle : (eT' 0).1 ≤ (eT' hidx).1 := eT'.monotone (Fin.zero_le hidx)
            simpa [hidx] using hle
          · exact hℓ₀_min (eT' 0).1 (eT' 0).2
        have hsum_eq : ∑ ℓ ∈ T.erase ℓ₀, Δx * (1 / (2 * (B : ℝ) * z ℓ)) =
            (1 / (2 * (B : ℝ))) * ∑ i : Fin n, Δx / z (eT' (Fin.succ i)).1 := by
          rw [Finset.mul_sum]
          have hbij : ∑ ℓ ∈ T.erase ℓ₀, Δx * (1 / (2 * (B : ℝ) * z ℓ)) =
              ∑ i : Fin n, Δx * (1 / (2 * (B : ℝ) * z (eT' (Fin.succ i)).1)) := by
            symm
            refine Finset.sum_bij (fun i _ => (eT' (Fin.succ i)).1) ?_ ?_ ?_ ?_
            · intro i _
              rw [Finset.mem_erase]
              refine ⟨?_, (eT' (Fin.succ i)).2⟩
              intro h
              have h0 := eT'.injective (Subtype.ext (h.trans he0.symm))
              exact Fin.succ_ne_zero i h0
            · intro i₁ _ i₂ _ h
              exact Fin.succ_injective n (eT'.injective (Subtype.ext h))
            · intro ℓ hℓ
              rw [Finset.mem_erase] at hℓ
              let idx := eT'.symm ⟨ℓ, hℓ.2⟩
              have hidx_ne : idx ≠ 0 := by
                intro h0; apply hℓ.1
                have := congrArg (fun a => (eT' a).1) h0
                simp [idx, he0] at this; exact this
              obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hidx_ne
              refine ⟨i, Finset.mem_univ i, ?_⟩
              rw [hi]; simp [idx]
            · intro _ _; rfl
          rw [hbij]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]
        have hch := hchain n (fun i => z (eT' i).1)
          (hz_rng (eT' 0).1 (eT' 0).2).1
          (hz_rng (eT' (Fin.last n)).1 (eT' (Fin.last n)).2).2
          (fun i => hz_step _ (eT' (Fin.castSucc i)).2 _ (eT' (Fin.succ i)).2
            (eT'.strictMono (@Fin.castSucc_lt_succ n i)))
        calc (1 / (2 * (B : ℝ))) * ∑ i : Fin n, Δx / z (eT' (Fin.succ i)).1
            ≤ (1 / (2 * (B : ℝ))) * Real.log (B : ℝ) :=
              mul_le_mul_of_nonneg_left hch (by positivity)
          _ = Real.log (B : ℝ) / (2 * (B : ℝ)) := by ring
      have htot : 1 / (2 * (B : ℝ)) + Real.log (B : ℝ) / (2 * (B : ℝ)) =
          (1 / 2 + Real.log (B : ℝ) / 2) / (B : ℝ) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
      have hlog : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
      positivity
  -- 3. Apply `hside_bd` to `SF_pos` and `SF_neg`
  have hpos_bd : ∑ ℓ ∈ SF_pos, Δx * dirMaj B (y ℓ) ≤ (1 / 2 + Real.log (B : ℝ) / 2) / (B : ℝ) := by
    have hle : ∑ ℓ ∈ SF_pos, Δx * dirMaj B (y ℓ) ≤ ∑ ℓ ∈ SF_pos, Δx * (1 / (2 * (B : ℝ) * y ℓ)) := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hm := Finset.mem_filter.mp hℓ
      have hS := hS_fin.mem_toFinset.mp hm.1
      have hpos_y : 0 < y ℓ := lt_trans (by positivity) hm.2
      have hdt : distT (y ℓ) = y ℓ := by
        rw [distT_eq_abs_of_abs_le_half (abs_le.mpr ⟨hS.1, hS.2.le⟩), abs_of_pos hpos_y]
      apply mul_le_mul_of_nonneg_left _ hΔx0.le
      unfold dirMaj; rw [hdt, if_neg hpos_y.ne']; exact min_le_right _ _
    refine le_trans hle (hside_bd SF_pos y ?_ ?_)
    · intro ℓ hℓ; have hm := Finset.mem_filter.mp hℓ; have hS := hS_fin.mem_toFinset.mp hm.1
      exact ⟨hm.2, hS.2.le⟩
    · intro ℓ₁ _ ℓ₂ _ hlt
      dsimp [y]
      have h1 : (ℓ₁ : ℝ) + 1 ≤ (ℓ₂ : ℝ) := by exact_mod_cast hlt
      nlinarith
  have hneg_bd : ∑ ℓ ∈ SF_neg, Δx * dirMaj B (y ℓ) ≤ (1 / 2 + Real.log (B : ℝ) / 2) / (B : ℝ) := by
    let T_neg : Finset ℤ := SF_neg.image Neg.neg
    let z : ℤ → ℝ := fun m => -y (-m)
    have hsum_eq : ∑ ℓ ∈ SF_neg, Δx * dirMaj B (y ℓ) ≤ ∑ m ∈ T_neg, Δx * (1 / (2 * (B : ℝ) * z m)) := by
      rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hm := Finset.mem_filter.mp hℓ
      have hS := hS_fin.mem_toFinset.mp hm.1
      have hneg_y : y ℓ < 0 := lt_trans hm.2 (neg_lt_zero.mpr (by positivity))
      have hdt : distT (y ℓ) = -y ℓ := by
        rw [distT_eq_abs_of_abs_le_half (abs_le.mpr ⟨hS.1, hS.2.le⟩), abs_of_neg hneg_y]
      apply mul_le_mul_of_nonneg_left _ hΔx0.le
      unfold dirMaj; dsimp [z]; rw [neg_neg, hdt, if_neg (by linarith)]; exact min_le_right _ _
    refine le_trans hsum_eq (hside_bd T_neg z ?_ ?_)
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨ℓ, hℓ, rfl⟩
      have hfm := Finset.mem_filter.mp hℓ
      have hS := hS_fin.mem_toFinset.mp hfm.1
      dsimp [z]; rw [neg_neg]; exact ⟨by linarith [hfm.2], by linarith [hS.1]⟩
    · intro m₁ _ m₂ _ hlt
      dsimp [z, y]
      have h1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      push_cast; nlinarith
  linarith [show 3 / (B : ℝ) + (1 / 2 + Real.log (B : ℝ) / 2) / (B : ℝ) +
      (1 / 2 + Real.log (B : ℝ) / 2) / (B : ℝ) = (4 + Real.log (B : ℝ)) / (B : ℝ) by ring]

/-- Master weighted Riemann-sum bound: uniformly in `lam ∈ (0, 1]` and `θ : ℝ`,
`∑' ℓ : ℤ, wWeight (lam / B) ℓ * |hHat B lam ℓ| * dirMaj B (θ + ℓ * lam / B) ≤ 320 * (4 + log B) / B`. -/
lemma weighted_hHat_dirMaj_sum {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (θ : ℝ) :
    let Δx := lam / (B : ℝ)
    Summable (fun ℓ : ℤ => wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ + (ℓ : ℝ) * Δx)) ∧
      ∑' ℓ : ℤ, wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ + (ℓ : ℝ) * Δx) ≤
        320 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
  dsimp only
  set Δx := lam / (B : ℝ)
  have hB10 : 10 ≤ B := by omega
  have hΔx0 : 0 < Δx := by positivity
  have hΔx1 : Δx ≤ 1 / (B : ℝ) := div_le_div_of_nonneg_right hlam1 (by positivity)
  -- Shift θ to `θ' ∈ [-1/2, 1/2]`
  obtain ⟨k₀, hk₀⟩ := exists_int_distT θ
  set θ' := θ - k₀
  have hθ'_abs : |θ'| ≤ 1 / 2 := hk₀.symm ▸ distT_le_half θ
  have hdir_eq : ∀ ℓ : ℤ, dirMaj B (θ + (ℓ : ℝ) * Δx) = dirMaj B (θ' + (ℓ : ℝ) * Δx) := fun ℓ => by
    have : θ + (ℓ : ℝ) * Δx = (θ' + (ℓ : ℝ) * Δx) + k₀ := by dsimp [θ']; ring
    rw [this, dirMaj_add_int]
  simp_rw [hdir_eq]
  -- Envelope `E_w(m)`: for `θ' + ℓ * Δx ∈ [m - 1/2, m + 1/2)`, we have `|ℓ * Δx| ≥ max(0, |m| - 1)`
  let E_w : ℤ → ℝ := fun m =>
    if m.natAbs ≤ 3 then 45 else 576 / (Real.pi ^ 5 * ((m.natAbs - 1 : ℕ) : ℝ) ^ 3)
  have hEw_pos : ∀ m : ℤ, 0 ≤ E_w m := fun m => by
    dsimp [E_w]; split_ifs <;> positivity
  -- Bound each term in unit interval `m` by `E_w m * Δx * dirMaj B (θ' - m + ℓ * Δx)`
  have hEw_bound : ∀ (m ℓ : ℤ),
      -(1 / 2 : ℝ) ≤ (θ' - (m : ℝ)) + (ℓ : ℝ) * Δx →
      (θ' - (m : ℝ)) + (ℓ : ℝ) * Δx < 1 / 2 →
      wWeight Δx ℓ * |hHat B lam ℓ| ≤ E_w m * Δx := by
    intro m ℓ hlo hhi
    set x := |(ℓ : ℝ)| * Δx
    have hhat := abs_hHat_le hB hlam0 ℓ
    dsimp only at hhat
    have hx_ge : ((m.natAbs - 1 : ℕ) : ℝ) ≤ x := by
      by_cases hm0 : m.natAbs = 0
      · simp [hm0]; positivity
      · have h1 : |(m : ℝ)| - 1 ≤ |(ℓ : ℝ) * Δx| := by
          have h2 : |(θ' - (m : ℝ)) + (ℓ : ℝ) * Δx| ≤ 1 / 2 := abs_le.mpr ⟨hlo, hhi.le⟩
          have h3 : |(m : ℝ)| - |θ'| ≤ |(m : ℝ) - θ'| := by
            have := abs_sub_abs_le_abs_sub (m : ℝ) θ'; linarith
          have h4 : |(m : ℝ) - θ'| - |(ℓ : ℝ) * Δx| ≤ |(θ' - (m : ℝ)) + (ℓ : ℝ) * Δx| := by
            have := abs_sub_abs_le_abs_sub ((m : ℝ) - θ') ((ℓ : ℝ) * Δx)
            have heq : ((m : ℝ) - θ') - (ℓ : ℝ) * Δx = -((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) := by ring
            rw [heq, abs_neg] at this; linarith
          linarith
        have hcast : ((m.natAbs - 1 : ℕ) : ℝ) = |(m : ℝ)| - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m.natAbs), Nat.cast_one,
            ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [hcast, show x = |(ℓ : ℝ) * Δx| by rw [abs_mul, abs_of_pos hΔx0]]
        exact h1
    dsimp [E_w]
    by_cases hm3 : m.natAbs ≤ 3
    · rw [if_pos hm3]
      by_cases hx2 : x ≤ 2
      · rw [if_pos hx2] at hhat
        have hw9 : wWeight Δx ℓ ≤ 9 := by
          unfold wWeight
          have h1 : 1 + |(ℓ : ℝ)| * Δx ≤ 3 := by dsimp [x] at hx2; linarith
          have h2 : (1 + |(ℓ : ℝ)| * Δx) ^ 2 ≤ (3 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          linarith
        calc wWeight Δx ℓ * |hHat B lam ℓ| ≤ 9 * (Δx * 5) :=
              mul_le_mul hw9 hhat (abs_nonneg _) (by norm_num)
          _ = 45 * Δx := by ring
      · rw [if_neg hx2] at hhat
        push Not at hx2
        have hw : wWeight Δx ℓ ≤ (1.5 * x) ^ 2 := by
          unfold wWeight; exact pow_le_pow_left₀ (by positivity) (by dsimp [x]; linarith) 2
        have hpi3 : (3 : ℝ) ^ 5 ≤ Real.pi ^ 5 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 5
        have hx3 : (2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx2.le 3
        calc wWeight Δx ℓ * |hHat B lam ℓ|
            ≤ (1.5 * x) ^ 2 * (Δx * (256 / (Real.pi ^ 5 * x ^ 5))) :=
              mul_le_mul hw hhat (abs_nonneg _) (by positivity)
          _ = (576 / (Real.pi ^ 5 * x ^ 3)) * Δx := by
              have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
              have hx0 : x ≠ 0 := by linarith
              field_simp [hpi, hx0]; ring
          _ ≤ 45 * Δx := by
              apply mul_le_mul_of_nonneg_right _ hΔx0.le
              rw [div_le_iff₀ (by positivity)]
              have hprod3 : (3 : ℝ) ^ 5 * (2 : ℝ) ^ 3 ≤ Real.pi ^ 5 * x ^ 3 :=
                mul_le_mul hpi3 hx3 (by norm_num) (by positivity)
              linarith
    · rw [if_neg hm3]
      have hm4 : 3 ≤ m.natAbs - 1 := by omega
      have hx2 : ¬ x ≤ 2 := by
        have : (3 : ℝ) ≤ ((m.natAbs - 1 : ℕ) : ℝ) := by exact_mod_cast hm4
        linarith
      rw [if_neg hx2] at hhat
      have hx_gt2 : 2 < x := not_le.mp hx2
      have hw : wWeight Δx ℓ ≤ (1.5 * x) ^ 2 := by
        unfold wWeight; exact pow_le_pow_left₀ (by positivity) (by dsimp [x]; linarith) 2
      have hpow3 : ((m.natAbs - 1 : ℕ) : ℝ) ^ 3 ≤ x ^ 3 :=
        pow_le_pow_left₀ (by positivity) hx_ge 3
      calc wWeight Δx ℓ * |hHat B lam ℓ|
          ≤ (1.5 * x) ^ 2 * (Δx * (256 / (Real.pi ^ 5 * x ^ 5))) :=
            mul_le_mul hw hhat (abs_nonneg _) (by positivity)
        _ = (576 / (Real.pi ^ 5 * x ^ 3)) * Δx := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            have hx0 : x ≠ 0 := by linarith
            field_simp [hpi, hx0]; ring
        _ ≤ (576 / (Real.pi ^ 5 * ((m.natAbs - 1 : ℕ) : ℝ) ^ 3)) * Δx := by
            apply mul_le_mul_of_nonneg_right _ hΔx0.le
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity [show (0 : ℝ) < ((m.natAbs - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 0 < m.natAbs - 1)]) (by gcongr)
  -- Sum `E_w m` over `m : ℤ`: `≤ 7 * 45 + 2 * (576 / π^5) * (∑_{k ≥ 3} 1/k^3) < 320`
  have hEw_summ : Summable E_w := by
    have hnat3 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 3)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hint3 : Summable (fun m : ℤ => (576 / Real.pi ^ 5) * (1 / (((m.natAbs - 1 : ℕ) : ℝ) ^ 3))) := by
      have hpos3 : Summable (fun n : ℕ => (576 / Real.pi ^ 5) * (1 / (((n - 1 : ℕ) : ℝ) ^ 3))) := by
        refine (summable_nat_add_iff 1).mp ?_
        exact (hnat3.mul_left (576 / Real.pi ^ 5)).congr fun n => by
          have : n + 1 - 1 = n := Nat.add_sub_cancel n 1
          rw [this]
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hpos3.congr fun n => by rw [Int.natAbs_natCast],
        hpos3.congr fun n => by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
    have hfin_s : Summable (fun m : ℤ => if m ∈ Finset.Icc (-3 : ℤ) 3 then (45 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-3 : ℤ) 3) (fun _ hm => if_neg hm)
    refine Summable.of_nonneg_of_le hEw_pos (fun m => ?_) (hfin_s.add hint3)
    dsimp [E_w]
    by_cases hm3 : m.natAbs ≤ 3
    · have hmem : m ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr (by omega)
      rw [if_pos hm3, if_pos hmem]
      linarith [show 0 ≤ (576 / Real.pi ^ 5) * (1 / (((m.natAbs - 1 : ℕ) : ℝ) ^ 3)) by positivity]
    · have hnot : m ∉ Finset.Icc (-3 : ℤ) 3 := fun h => by
        have := Finset.mem_Icc.mp h; omega
      rw [if_neg hm3, if_neg hnot, zero_add]
      apply le_of_eq; ring
  have hEw_sum_le : ∑' m : ℤ, E_w m ≤ 320 := by
    -- Split `ℤ` into `[-3, 3]` (7 terms of 45 = 315) and `|m| ≥ 4` (2 * ∑_{k ≥ 3} 576 / (π^5 k^3) ≤ 5)
    have htail_nat : ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3 ≤ 1 / 8 := by
      -- Compare `1 / (k + 3)^3 ≤ 1 / ((k + 2) * (k + 3)) = 1/(k+2) - 1/(k+3)`? No, `1/(k+3)^3 ≤ (1/3) * (1/(k+2) - 1/(k+3))`!
      -- Even simpler: `1 / (k + 3)^3 ≤ (1 / 4) * (1 / (k + 2) - 1 / (k + 3))`?
      -- Check: `(k+2)(k+3) / (k+3)^3 = (k+2)/(k+3)^2 ≤ 1/4` iff `4k + 8 ≤ k^2 + 6k + 9` iff `0 ≤ k^2 + 2k + 1` — ALWAYS TRUE!!
      -- And `∑_{k ≥ 0} (1/(k+2) - 1/(k+3)) = 1/2`, so `1/4 * 1/2 = 1/8`!!
      have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) (1 / 2) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
          have : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ k + 3)
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) this))]
        have hpart_sum : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) =
              1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
          intro N; induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart_sum]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
          (tendsto_one_div_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.sub h0
      have hle_k : ∀ k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3 ≤
          (1 / 4 : ℝ) * ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) := by
        intro k
        have h1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
        have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
            1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']; push_cast; ring
        rw [hdiff, mul_one_div, div_div, one_div_le_one_div (by positivity) (by positivity)]
        push_cast
        have hsq : 4 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 3) ^ 2 := by nlinarith
        have h3 := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3)
        linarith [show ((k : ℝ) + 3) ^ 2 * ((k : ℝ) + 3) = ((k : ℝ) + 3) ^ 3 by ring]
      have hsumm_lhs : Summable (fun k : ℕ => (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3) :=
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective (add_left_injective 3)
      calc ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3
          ≤ ∑' k : ℕ, (1 / 4 : ℝ) * ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) :=
            Summable.tsum_le_tsum hle_k hsumm_lhs (htel.summable.mul_left _)
        _ = (1 / 4 : ℝ) * (1 / 2) := by rw [tsum_mul_left, htel.tsum_eq]
        _ = 1 / 8 := by norm_num
    have hsumm_k3 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective (add_left_injective 3)
    have hpi5 : (243 : ℝ) ≤ Real.pi ^ 5 := by
      have : (3 : ℝ) ^ 5 ≤ Real.pi ^ 5 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 5
      linarith
    have hconst : 576 / Real.pi ^ 5 * (1 / 8) ≤ 1 := by
      have hrew : 576 / Real.pi ^ 5 * (1 / 8) = 72 / Real.pi ^ 5 := by ring
      rw [hrew, div_le_iff₀ (by positivity)]
      linarith
    -- Bound every finite sum `∑ m ∈ s, E_w m ≤ 315 + 1 + 1 ≤ 320` directly!
    refine Real.tsum_le_of_sum_le hEw_pos fun s => ?_
    let s_mid := s.filter (fun m : ℤ => m.natAbs ≤ 3)
    let s_pos := s.filter (fun m : ℤ => 4 ≤ m)
    let s_neg := s.filter (fun m : ℤ => m ≤ -4)
    have hsub_u : s ⊆ s_mid ∪ (s_pos ∪ s_neg) := by
      intro m hm
      simp only [s_mid, s_pos, s_neg, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : m.natAbs ≤ 3
      · exact Or.inl ⟨hm, h1⟩
      · right; by_cases h2 : 4 ≤ m
        · exact Or.inl ⟨hm, h2⟩
        · exact Or.inr ⟨hm, by omega⟩
    have hmid_bd : ∑ m ∈ s_mid, E_w m ≤ 315 := by
      have hsub_icc : s_mid ⊆ Finset.Icc (-3 : ℤ) 3 := fun m hm =>
        Finset.mem_Icc.mpr (by have := (Finset.mem_filter.mp hm).2; omega)
      have hcard : s_mid.card ≤ 7 := by
        have := Finset.card_le_card hsub_icc
        rw [Int.card_Icc] at this; omega
      calc ∑ m ∈ s_mid, E_w m
          ≤ ∑ _m ∈ s_mid, (45 : ℝ) := Finset.sum_le_sum fun m hm => by
            dsimp [E_w]; rw [if_pos (Finset.mem_filter.mp hm).2]
        _ = (s_mid.card : ℝ) * 45 := by simp [nsmul_eq_mul]
        _ ≤ 7 * 45 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
        _ = 315 := by norm_num
    have hpos_bd : ∑ m ∈ s_pos, E_w m ≤ 1 := by
      have hmap : ∑ m ∈ s_pos, E_w m =
          (576 / Real.pi ^ 5) * ∑ k ∈ s_pos.image (fun m : ℤ => (m - 4).toNat), (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3 := by
        rw [Finset.mul_sum, Finset.sum_image (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2; omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm4 := (Finset.mem_filter.mp hm).2
        dsimp [E_w]; rw [if_neg (by omega)]
        have hkeq : (m - 4).toNat + 3 = m.natAbs - 1 := by omega
        rw [hkeq]; ring
      rw [hmap]
      calc (576 / Real.pi ^ 5) * ∑ k ∈ s_pos.image (fun m : ℤ => (m - 4).toNat), (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3
          ≤ (576 / Real.pi ^ 5) * ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (hsumm_k3.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
        _ ≤ (576 / Real.pi ^ 5) * (1 / 8) := mul_le_mul_of_nonneg_left htail_nat (by positivity)
        _ ≤ 1 := hconst
    have hneg_bd : ∑ m ∈ s_neg, E_w m ≤ 1 := by
      have hmap : ∑ m ∈ s_neg, E_w m =
          (576 / Real.pi ^ 5) * ∑ k ∈ s_neg.image (fun m : ℤ => (-m - 4).toNat), (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3 := by
        rw [Finset.mul_sum, Finset.sum_image (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2; omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm4 := (Finset.mem_filter.mp hm).2
        dsimp [E_w]; rw [if_neg (by omega)]
        have hkeq : (-m - 4).toNat + 3 = m.natAbs - 1 := by omega
        rw [hkeq]; ring
      rw [hmap]
      calc (576 / Real.pi ^ 5) * ∑ k ∈ s_neg.image (fun m : ℤ => (-m - 4).toNat), (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3
          ≤ (576 / Real.pi ^ 5) * ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (hsumm_k3.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
        _ ≤ (576 / Real.pi ^ 5) * (1 / 8) := mul_le_mul_of_nonneg_left htail_nat (by positivity)
        _ ≤ 1 := hconst
    calc ∑ m ∈ s, E_w m
        ≤ ∑ m ∈ s_mid ∪ (s_pos ∪ s_neg), E_w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun m _ _ => hEw_pos m)
      _ ≤ (∑ m ∈ s_mid, E_w m) + ∑ m ∈ s_pos ∪ s_neg, E_w m :=
          finset_sum_union_le (fun m _ => hEw_pos m)
      _ ≤ (∑ m ∈ s_mid, E_w m) + ((∑ m ∈ s_pos, E_w m) + ∑ m ∈ s_neg, E_w m) := by
          gcongr; exact finset_sum_union_le (fun m _ => hEw_pos m)
      _ ≤ 315 + (1 + 1) := by linarith
      _ ≤ 320 := by norm_num
  -- Partition any finite set `s : Finset ℤ` by `m_of ℓ = ⌊θ' + ℓ * Δx + 1/2⌋`!
  let m_of : ℤ → ℤ := fun ℓ => ⌊θ' + (ℓ : ℝ) * Δx + 1 / 2⌋
  have hm_cell : ∀ ℓ : ℤ,
      -(1 / 2 : ℝ) ≤ (θ' - (m_of ℓ : ℝ)) + (ℓ : ℝ) * Δx ∧
      (θ' - (m_of ℓ : ℝ)) + (ℓ : ℝ) * Δx < 1 / 2 := fun ℓ => by
    have hfl := Int.floor_le (θ' + (ℓ : ℝ) * Δx + 1 / 2)
    have hlt := Int.lt_floor_add_one (θ' + (ℓ : ℝ) * Δx + 1 / 2)
    dsimp [m_of]; exact ⟨by linarith, by linarith⟩
  have hfin_bd : ∀ s : Finset ℤ,
      ∑ ℓ ∈ s, wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx) ≤
        320 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
    intro s
    let M_set : Finset ℤ := s.image m_of
    have hfib : ∑ ℓ ∈ s, wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx) =
        ∑ m ∈ M_set, ∑ ℓ ∈ s.filter (fun ℓ => m_of ℓ = m),
          wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx) :=
      (Finset.sum_fiberwise_of_maps_to (fun ℓ hℓ => Finset.mem_image_of_mem m_of hℓ) _).symm
    rw [hfib]
    have hper_m : ∀ m ∈ M_set,
        ∑ ℓ ∈ s.filter (fun ℓ => m_of ℓ = m),
          wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx) ≤
        E_w m * ((4 + Real.log (B : ℝ)) / (B : ℝ)) := by
      intro m _
      have hunit := unit_interval_dirMaj_sum hB10 hΔx0 hΔx1 (θ' - (m : ℝ))
      let cell_m : Set ℤ := {ℓ : ℤ | -(1 / 2 : ℝ) ≤ (θ' - (m : ℝ)) + (ℓ : ℝ) * Δx ∧ (θ' - (m : ℝ)) + (ℓ : ℝ) * Δx < 1 / 2}
      have hsub_cell : s.filter (fun ℓ => m_of ℓ = m) ⊆ hunit.1.toFinset := by
        intro ℓ hℓ
        have heq := (Finset.mem_filter.mp hℓ).2
        rw [Set.Finite.mem_toFinset]
        have hc := hm_cell ℓ; rw [heq] at hc; exact hc
      have htsum_eq : ∑ ℓ ∈ hunit.1.toFinset, Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) =
          ∑' ℓ : ℤ, (if ℓ ∈ cell_m then Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) else 0) := by
        symm
        have h1 : (∑' ℓ : ℤ, if ℓ ∈ cell_m then Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) else 0) =
            ∑ ℓ ∈ hunit.1.toFinset, if ℓ ∈ cell_m then Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) else 0 :=
          tsum_eq_sum (fun ℓ hℓ => if_neg (fun h => hℓ (hunit.1.mem_toFinset.mpr h)))
        exact h1.trans (Finset.sum_congr rfl fun ℓ hℓ => if_pos (hunit.1.mem_toFinset.mp hℓ))
      calc ∑ ℓ ∈ s.filter (fun ℓ => m_of ℓ = m),
              wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx)
          ≤ ∑ ℓ ∈ s.filter (fun ℓ => m_of ℓ = m),
              E_w m * (Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have heq := (Finset.mem_filter.mp hℓ).2
            have hc := hm_cell ℓ; rw [heq] at hc
            have hbd := hEw_bound m ℓ hc.1 hc.2
            have hdeq : dirMaj B (θ' + (ℓ : ℝ) * Δx) = dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) := by
              have : θ' + (ℓ : ℝ) * Δx = ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) + m := by ring
              rw [this, dirMaj_add_int]
            rw [hdeq]
            calc wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx)
                ≤ (E_w m * Δx) * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) :=
                  mul_le_mul_of_nonneg_right hbd (dirMaj_nonneg B _)
              _ = E_w m * (Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx)) := by ring
        _ = E_w m * ∑ ℓ ∈ s.filter (fun ℓ => m_of ℓ = m), Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ E_w m * ∑ ℓ ∈ hunit.1.toFinset, Δx * dirMaj B ((θ' - (m : ℝ)) + (ℓ : ℝ) * Δx) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_cell (fun _ _ _ => mul_nonneg hΔx0.le (dirMaj_nonneg B _)))
              (hEw_pos m)
        _ ≤ E_w m * ((4 + Real.log (B : ℝ)) / (B : ℝ)) := by
            rw [htsum_eq]; exact mul_le_mul_of_nonneg_left hunit.2 (hEw_pos m)
    have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B))
    calc ∑ m ∈ M_set, ∑ ℓ ∈ s.filter (fun ℓ => m_of ℓ = m),
            wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx)
        ≤ ∑ m ∈ M_set, E_w m * ((4 + Real.log (B : ℝ)) / (B : ℝ)) := Finset.sum_le_sum hper_m
      _ = (∑ m ∈ M_set, E_w m) * ((4 + Real.log (B : ℝ)) / (B : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' m : ℤ, E_w m) * ((4 + Real.log (B : ℝ)) / (B : ℝ)) :=
          mul_le_mul_of_nonneg_right (hEw_summ.sum_le_tsum M_set (fun m _ => hEw_pos m)) (by positivity)
      _ ≤ 320 * ((4 + Real.log (B : ℝ)) / (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hEw_sum_le (by positivity)
      _ = 320 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by ring
  have hnn : ∀ ℓ : ℤ, 0 ≤ wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx) :=
    fun ℓ => mul_nonneg (mul_nonneg (wWeight_pos hΔx0.le ℓ).le (abs_nonneg _)) (dirMaj_nonneg B _)
  exact ⟨summable_of_sum_le hnn hfin_bd, Real.tsum_le_of_sum_le hnn hfin_bd⟩

/-! ### 6. Functions `F_k, H_k, N_k, Ψ_k` and their Fourier coefficients `Ψ_hat` -/

noncomputable def F_fn (B : ℕ) (lam u θ : ℝ) : ℂ :=
  (B : ℂ)⁻¹ * ∑ d ∈ Finset.range B,
    (hBump B lam (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ)) : ℂ) * e ((d : ℝ) * θ)

noncomputable def H_fn (B : ℕ) (lam u : ℝ) : ℂ := F_fn B lam u 0

noncomputable def N_fn (B : ℕ) (lam u θ : ℝ) : ℂ :=
  H_fn B lam u * gDir B θ - F_fn B lam u θ

noncomputable def Psi_fn (B : ℕ) (lam u θ : ℝ) : ℂ :=
  N_fn B lam u θ / (1 - H_fn B lam u)

noncomputable def F_hat (B : ℕ) (lam θ : ℝ) (ℓ : ℤ) : ℂ :=
  (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) * gDir B (θ + (ℓ : ℝ) * lam / (B : ℝ))

noncomputable def H_hat (B : ℕ) (lam : ℝ) (ℓ : ℤ) : ℂ := F_hat B lam 0 ℓ

noncomputable def N_hat (B : ℕ) (lam θ : ℝ) (ℓ : ℤ) : ℂ :=
  H_hat B lam ℓ * gDir B θ - F_hat B lam θ ℓ

noncomputable def Psi_hat (B : ℕ) (lam θ : ℝ) : ℤ → ℂ :=
  wConv (N_hat B lam θ) (wInvSub (H_hat B lam))

lemma hasSum_F_fn {B : ℕ} (hB : 100 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (u θ : ℝ) :
    HasSum (fun ℓ : ℤ => F_hat B lam θ ℓ * e ((ℓ : ℝ) * u)) (F_fn B lam u θ) := by
  unfold F_fn
  have hterm : ∀ d ∈ Finset.range B,
      HasSum (fun ℓ : ℤ => (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam * ((d : ℝ) + 1 / 2) / (B : ℝ) + (d : ℝ) * θ) * e ((ℓ : ℝ) * u))
        ((hBump B lam (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ)) : ℂ) * e ((d : ℝ) * θ)) := by
    intro d _
    have h1 := (hasSum_hBump hB hlam0 hlam1 (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ))).mul_right (e ((d : ℝ) * θ))
    refine h1.congr_fun fun ℓ => ?_
    have hexp : (ℓ : ℝ) * (u + lam * ((d : ℝ) + 1 / 2) / (B : ℝ)) =
        (ℓ : ℝ) * u + (ℓ : ℝ) * lam * ((d : ℝ) + 1 / 2) / (B : ℝ) := by ring
    rw [hexp, e_add, e_add]; ring
  have hsum := (hasSum_sum hterm).mul_left (B : ℂ)⁻¹
  refine hsum.congr_fun fun ℓ => ?_
  unfold F_hat gDir
  have hpull : (B : ℂ)⁻¹ * ∑ d ∈ Finset.range B,
      (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam * ((d : ℝ) + 1 / 2) / (B : ℝ) + (d : ℝ) * θ) * e ((ℓ : ℝ) * u) =
      (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) *
        ((B : ℂ)⁻¹ * ∑ d ∈ Finset.range B, e ((d : ℝ) * (θ + (ℓ : ℝ) * lam / (B : ℝ)))) * e ((ℓ : ℝ) * u) := by
    rw [Finset.mul_sum]
    have hconst : (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) *
        ((B : ℂ)⁻¹ * ∑ d ∈ Finset.range B, e ((d : ℝ) * (θ + (ℓ : ℝ) * lam / (B : ℝ)))) * e ((ℓ : ℝ) * u) =
        ∑ d ∈ Finset.range B, (B : ℂ)⁻¹ *
          ((hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) *
            e ((d : ℝ) * (θ + (ℓ : ℝ) * lam / (B : ℝ))) * e ((ℓ : ℝ) * u)) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hconst]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hexp : (ℓ : ℝ) * lam * ((d : ℝ) + 1 / 2) / (B : ℝ) + (d : ℝ) * θ =
        (ℓ : ℝ) * lam / (2 * (B : ℝ)) + (d : ℝ) * (θ + (ℓ : ℝ) * lam / (B : ℝ)) := by ring
    rw [hexp, e_add]; ring
  exact hpull.symm

lemma log_div_le_of_ge {B : ℕ} (hB : 10 ^ 7 ≤ B) :
    320 * (4 + Real.log (B : ℝ)) / (B : ℝ) ≤ 1 / 2 := by
  -- Use `Real.log x ≤ x ^ (1/2)`? Even simpler: `Real.log (B) ≤ B / 1000` (from `log y ≤ y - 1` applied to `y = B / 10000`? Wait: `log B = log(1000) + log(B/1000) ≤ 10 + B/1000`!)
  -- Even simpler: `Real.log (B / 10000) ≤ B / 10000` and `Real.log 10000 = 4 * Real.log 10 ≤ 4 * 10 = 40`!
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB7 : (10 ^ 7 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlog : Real.log (B : ℝ) ≤ 100 + (B : ℝ) / 10000 := by
    have h1 : Real.log (B : ℝ) = Real.log 10000 + Real.log ((B : ℝ) / 10000) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h2 : Real.log ((B : ℝ) / 10000) ≤ (B : ℝ) / 10000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : Real.log (10000 : ℝ) ≤ 100 := by
      have : (10000 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
      calc Real.log (10000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 14) := Real.log_le_log (by norm_num) this
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 14 * 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 100 := by norm_num
    linarith
  rw [div_le_iff₀ hB_pos]
  nlinarith

/-- Master Lemma 3.1: `Psi_hat` represents `Psi_fn` and satisfies uniform & small-`θ` weighted
Wiener bounds (which also give the frequency-tail bound automatically via `tail_sum_le_wNorm`). -/
theorem psi_hat_master {B : ℕ} (hB : 10 ^ 7 ≤ B) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (θ : ℝ) :
    let Δx := lam / (B : ℝ)
    wSummable Δx (Psi_hat B lam θ) ∧
      (∀ u : ℝ, HasSum (fun ℓ : ℤ => Psi_hat B lam θ ℓ * e ((ℓ : ℝ) * u)) (Psi_fn B lam u θ)) ∧
      wNorm Δx (Psi_hat B lam θ) ≤ 1280 * (4 + Real.log (B : ℝ)) / (B : ℝ) ∧
      (distT θ ≤ 1 / (4 * (B : ℝ)) →
        wNorm Δx (Psi_hat B lam θ) ≤ 16384 * ((B : ℝ) * distT θ) * (4 + Real.log (B : ℝ)) / (B : ℝ)) := by
  dsimp only
  set Δx := lam / (B : ℝ)
  have hB100 : 100 ≤ B := by omega
  have hB10 : 10 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hΔx0 : 0 < Δx := by positivity
  -- Bound `F_hat B lam θ'` for any `θ'`
  have hF_bd : ∀ θ' : ℝ, wSummable Δx (F_hat B lam θ') ∧
      wNorm Δx (F_hat B lam θ') ≤ 320 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
    intro θ'
    obtain ⟨hs, hle⟩ := weighted_hHat_dirMaj_sum hB100 hlam0 hlam1 θ'
    have hpt : ∀ ℓ : ℤ, wWeight Δx ℓ * ‖F_hat B lam θ' ℓ‖ ≤
        wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (θ' + (ℓ : ℝ) * Δx) := by
      intro ℓ
      unfold F_hat
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one, ← mul_assoc]
      have harg : θ' + (ℓ : ℝ) * lam / (B : ℝ) = θ' + (ℓ : ℝ) * Δx := by dsimp [Δx]; ring
      rw [harg]
      exact mul_le_mul_of_nonneg_left (norm_gDir_le_dirMaj hB1 _)
        (mul_nonneg (wWeight_pos hΔx0.le ℓ).le (abs_nonneg _))
    have hws : wSummable Δx (F_hat B lam θ') :=
      Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (wWeight_pos hΔx0.le ℓ).le (norm_nonneg _)) hpt hs
    exact ⟨hws, le_trans (Summable.tsum_le_tsum hpt hws hs) hle⟩
  have hH_bd := hF_bd 0
  have hH_half : wNorm Δx (H_hat B lam) ≤ 1 / 2 :=
    le_trans hH_bd.2 (log_div_le_of_ge hB)
  obtain ⟨hR_summ, hR_norm, hR_eval⟩ := wInvSub_spec hΔx0.le hH_bd.1 hH_half
  -- Bound `N_hat B lam θ` in general
  have hN_gen : wSummable Δx (N_hat B lam θ) ∧
      wNorm Δx (N_hat B lam θ) ≤ 640 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
    have hpt : ∀ ℓ : ℤ, wWeight Δx ℓ * ‖N_hat B lam θ ℓ‖ ≤
        wWeight Δx ℓ * ‖H_hat B lam ℓ‖ + wWeight Δx ℓ * ‖F_hat B lam θ ℓ‖ := by
      intro ℓ
      unfold N_hat
      have htri : ‖H_hat B lam ℓ * gDir B θ - F_hat B lam θ ℓ‖ ≤
          ‖H_hat B lam ℓ‖ + ‖F_hat B lam θ ℓ‖ := by
        calc ‖H_hat B lam ℓ * gDir B θ - F_hat B lam θ ℓ‖
            ≤ ‖H_hat B lam ℓ * gDir B θ‖ + ‖F_hat B lam θ ℓ‖ := norm_sub_le _ _
          _ = ‖H_hat B lam ℓ‖ * ‖gDir B θ‖ + ‖F_hat B lam θ ℓ‖ := by rw [norm_mul]
          _ ≤ ‖H_hat B lam ℓ‖ * 1 + ‖F_hat B lam θ ℓ‖ := by gcongr; exact norm_gDir_le_one hB1 θ
          _ = ‖H_hat B lam ℓ‖ + ‖F_hat B lam θ ℓ‖ := by rw [mul_one]
      have hw := (wWeight_pos hΔx0.le ℓ).le
      nlinarith
    have hsum_add : Summable (fun ℓ : ℤ => wWeight Δx ℓ * ‖H_hat B lam ℓ‖ + wWeight Δx ℓ * ‖F_hat B lam θ ℓ‖) :=
      hH_bd.1.add (hF_bd θ).1
    have hNs : wSummable Δx (N_hat B lam θ) :=
      Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (wWeight_pos hΔx0.le ℓ).le (norm_nonneg _)) hpt hsum_add
    refine ⟨hNs, ?_⟩
    calc wNorm Δx (N_hat B lam θ)
        ≤ ∑' ℓ : ℤ, (wWeight Δx ℓ * ‖H_hat B lam ℓ‖ + wWeight Δx ℓ * ‖F_hat B lam θ ℓ‖) :=
          Summable.tsum_le_tsum hpt hNs hsum_add
      _ = wNorm Δx (H_hat B lam) + wNorm Δx (F_hat B lam θ) := hH_bd.1.tsum_add (hF_bd θ).1
      _ ≤ 320 * (4 + Real.log (B : ℝ)) / (B : ℝ) + 320 * (4 + Real.log (B : ℝ)) / (B : ℝ) :=
          add_le_add hH_bd.2 (hF_bd θ).2
      _ = 640 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by ring
  obtain ⟨hPsi_summ, hPsi_le⟩ := wConv_wSummable_and_le hΔx0.le hN_gen.1 hR_summ
  refine ⟨hPsi_summ, fun u => ?_, ?_, fun hθ_small => ?_⟩
  · -- Pointwise sum equals `Psi_fn B lam u θ`
    have hHu := hasSum_F_fn hB100 hlam0 hlam1 u 0
    have hFu := hasSum_F_fn hB100 hlam0 hlam1 u θ
    have hNu : HasSum (fun ℓ : ℤ => N_hat B lam θ ℓ * e ((ℓ : ℝ) * u)) (N_fn B lam u θ) := by
      have h1 := (hHu.mul_right (gDir B θ)).sub hFu
      refine h1.congr_fun fun ℓ => ?_
      unfold N_hat H_hat; ring
    have hRu := hR_eval u (H_fn B lam u) hHu
    have hprod := hasSum_wConv hΔx0.le hN_gen.1 hR_summ hNu hRu
    have hH_eq : H_hat B lam = F_hat B lam 0 := funext fun _ => rfl
    rw [← hH_eq] at hprod
    simpa [Psi_hat, Psi_fn, div_eq_mul_inv] using hprod
  · calc wNorm Δx (Psi_hat B lam θ)
        ≤ wNorm Δx (N_hat B lam θ) * wNorm Δx (wInvSub (H_hat B lam)) := hPsi_le
      _ ≤ (640 * (4 + Real.log (B : ℝ)) / (B : ℝ)) * 2 :=
          mul_le_mul hN_gen.2 hR_norm (wNorm_nonneg hΔx0.le _) (by
            have : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1); positivity)
      _ = 1280 * (4 + Real.log (B : ℝ)) / (B : ℝ) := by ring
  · -- Small-`θ` bound: `‖N_hat‖_w ≤ 8π (B distT θ) * 320 (4 + log B) / B`
    obtain ⟨hs0, hle0⟩ := weighted_hHat_dirMaj_sum hB100 hlam0 hlam1 0
    have hpt_small : ∀ ℓ : ℤ, wWeight Δx ℓ * ‖N_hat B lam θ ℓ‖ ≤
        (8 * Real.pi * ((B : ℝ) * distT θ)) *
          (wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (0 + (ℓ : ℝ) * Δx)) := by
      intro ℓ
      unfold N_hat H_hat F_hat
      have hfac : (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) *
          gDir B (0 + (ℓ : ℝ) * lam / (B : ℝ)) * gDir B θ -
          (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) *
          gDir B (θ + (ℓ : ℝ) * lam / (B : ℝ)) =
          (hHat B lam ℓ : ℂ) * e ((ℓ : ℝ) * lam / (2 * (B : ℝ))) *
          (gDir B ((ℓ : ℝ) * Δx) * gDir B θ - gDir B ((ℓ : ℝ) * Δx + θ)) := by
        have harg : (ℓ : ℝ) * lam / (B : ℝ) = (ℓ : ℝ) * Δx := by dsimp [Δx]; ring
        rw [zero_add, harg, add_comm θ _]; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
      have hdiff := norm_gDir_mul_sub_add_le hB10 (x := (ℓ : ℝ) * Δx) hθ_small
      rw [zero_add]
      calc wWeight Δx ℓ * (|hHat B lam ℓ| * ‖gDir B ((ℓ : ℝ) * Δx) * gDir B θ - gDir B ((ℓ : ℝ) * Δx + θ)‖)
          ≤ wWeight Δx ℓ * (|hHat B lam ℓ| * (8 * Real.pi * ((B : ℝ) * distT θ) * dirMaj B ((ℓ : ℝ) * Δx))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) (wWeight_pos hΔx0.le ℓ).le
        _ = (8 * Real.pi * ((B : ℝ) * distT θ)) * (wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B ((ℓ : ℝ) * Δx)) := by
            ring
    have hN_small : wNorm Δx (N_hat B lam θ) ≤
        (8 * Real.pi * ((B : ℝ) * distT θ)) * (320 * (4 + Real.log (B : ℝ)) / (B : ℝ)) := by
      calc wNorm Δx (N_hat B lam θ)
          ≤ ∑' ℓ : ℤ, (8 * Real.pi * ((B : ℝ) * distT θ)) *
              (wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (0 + (ℓ : ℝ) * Δx)) :=
            Summable.tsum_le_tsum hpt_small hN_gen.1 (hs0.mul_left _)
        _ = (8 * Real.pi * ((B : ℝ) * distT θ)) *
              ∑' ℓ : ℤ, wWeight Δx ℓ * |hHat B lam ℓ| * dirMaj B (0 + (ℓ : ℝ) * Δx) := tsum_mul_left
        _ ≤ (8 * Real.pi * ((B : ℝ) * distT θ)) * (320 * (4 + Real.log (B : ℝ)) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hle0 (by positivity [distT_nonneg θ])
    have hconst_pi : 8 * Real.pi * 320 * 2 ≤ 16384 := by
      have : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num : (3.15 : ℝ) < 3.2)
      linarith
    have hnn_rhs : 0 ≤ ((B : ℝ) * distT θ) * (4 + Real.log (B : ℝ)) / (B : ℝ) := by
      have : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB1)
      positivity [distT_nonneg θ]
    calc wNorm Δx (Psi_hat B lam θ)
        ≤ wNorm Δx (N_hat B lam θ) * wNorm Δx (wInvSub (H_hat B lam)) := hPsi_le
      _ ≤ ((8 * Real.pi * ((B : ℝ) * distT θ)) * (320 * (4 + Real.log (B : ℝ)) / (B : ℝ))) * 2 :=
          mul_le_mul hN_small hR_norm (wNorm_nonneg hΔx0.le _) (by positivity [distT_nonneg θ, Real.log_nonneg (by exact_mod_cast hB1 : (1 : ℝ) ≤ B)])
      _ = (8 * Real.pi * 320 * 2) * (((B : ℝ) * distT θ) * (4 + Real.log (B : ℝ)) / (B : ℝ)) := by ring
      _ ≤ 16384 * (((B : ℝ) * distT θ) * (4 + Real.log (B : ℝ)) / (B : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst_pi hnn_rhs
      _ = 16384 * ((B : ℝ) * distT θ) * (4 + Real.log (B : ℝ)) / (B : ℝ) := by ring

end BecherBugeaud261209007
