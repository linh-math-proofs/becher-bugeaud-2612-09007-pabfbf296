module

public import Defs
public import Alpoge.EffectiveSubspace
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

namespace BecherBugeaud261209007

open NumberField
open Alpoge.EffectiveSubspace.Arithmetic.Roth.Subspace
open Alpoge.EffectiveSubspace.ExplicitBounds.SubspaceTheorem
open scoped BigOperators Matrix

/-- A rational number `q` is a `T`-unit if it is nonzero and has norm `1` at every finite place
outside `T`. -/
def IsTUnit (T : Finset (FinitePlace ℚ)) (q : ℚ) : Prop :=
  q ≠ 0 ∧ ∀ v : FinitePlace ℚ, v ∉ T → v q = 1

/-! ### 1. Places of `ℚ` and `T`-units -/

lemma infinitePlace_rat_mult_eq_one (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hsum : ∑ w' : InfinitePlace ℚ, w'.mult = 1 := by
    simpa [Module.finrank_self] using InfinitePlace.sum_mult_eq (K := ℚ)
  have hpos : 0 < w.mult := InfinitePlace.mult_pos
  have hle : w.mult ≤ ∑ w' : InfinitePlace ℚ, w'.mult :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  omega

lemma infinitePlace_rat_subsingleton : Subsingleton (InfinitePlace ℚ) := by
  refine ⟨fun w₁ w₂ => ?_⟩
  by_contra hne
  have hsum : ∑ w' : InfinitePlace ℚ, w'.mult = 1 := by
    simpa [Module.finrank_self] using InfinitePlace.sum_mult_eq (K := ℚ)
  have hpair : w₁.mult + w₂.mult ≤ ∑ w' : InfinitePlace ℚ, w'.mult := by
    have hsub : ({w₁, w₂} : Finset (InfinitePlace ℚ)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : InfinitePlace ℚ => w.mult) hsub
      (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair hne] at h1
  have h1 := infinitePlace_rat_mult_eq_one w₁
  have h2 := infinitePlace_rat_mult_eq_one w₂
  omega

lemma infinitePlace_rat_nonempty : Nonempty (InfinitePlace ℚ) := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hsum : ∑ w' : InfinitePlace ℚ, w'.mult = 1 := by
    simpa [Module.finrank_self] using InfinitePlace.sum_mult_eq (K := ℚ)
  simp at hsum

lemma infinitePlace_rat_apply (w : InfinitePlace ℚ) (q : ℚ) : w q = |(q : ℝ)| := by
  simpa using InfinitePlace.map_ratCast w q

lemma prod_infinitePlace_rat (f : InfinitePlace ℚ → ℝ) (w : InfinitePlace ℚ) :
    ∏ w' : InfinitePlace ℚ, f w' = f w := by
  have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {w} := by
    ext w'; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact infinitePlace_rat_subsingleton.elim w' w
  rw [huniv, Finset.prod_singleton]

private lemma le_ciSup_fin {r : ℕ} (f : Fin r → ℝ) (i : Fin r) : f i ≤ ⨆ j : Fin r, f j :=
  le_ciSup (Set.finite_range f).bddAbove i

lemma finitePlace_rat_nat_le_one (v : FinitePlace ℚ) : ∀ n : ℕ, v (n : ℚ) ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (v.add_le (n : ℚ) 1) (max_le ih (by simp))

lemma finitePlace_rat_int_le_one (v : FinitePlace ℚ) (z : ℤ) : v (z : ℚ) ≤ 1 := by
  rcases Int.natAbs_eq z with h | h
  · rw [h]; simpa using finitePlace_rat_nat_le_one v z.natAbs
  · rw [h]; simpa [map_neg_eq_map] using finitePlace_rat_nat_le_one v z.natAbs

lemma finitePlace_rat_sum_le {ι : Type*} (v : FinitePlace ℚ) (s : Finset ι) (f : ι → ℚ)
    (M : ℝ) (h : ∀ i ∈ s, v (f i) ≤ M) (hM : 0 ≤ M) : v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

lemma finitePlace_rat_prod_outside_T {T : Finset (FinitePlace ℚ)} {q : ℚ} (hq : IsTUnit T q) :
    ∏ᶠ v : FinitePlace ℚ, v q = ∏ v ∈ T, v q := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra hvT
  exact hv (hq.2 v hvT)

lemma isTUnit_prod_formula {T : Finset (FinitePlace ℚ)} {q : ℚ} (hq : IsTUnit T q) :
    |(q : ℝ)| * ∏ v ∈ T, v q = 1 := by
  have hpf := NumberField.prod_abs_eq_one (K := ℚ) hq.1
  let w₀ : InfinitePlace ℚ := Classical.choice infinitePlace_rat_nonempty
  rw [prod_infinitePlace_rat _ w₀, infinitePlace_rat_mult_eq_one, pow_one, infinitePlace_rat_apply,
    finitePlace_rat_prod_outside_T hq] at hpf
  exact hpf

lemma isTUnit_one (T : Finset (FinitePlace ℚ)) : IsTUnit T 1 :=
  ⟨one_ne_zero, fun v _ => map_one v⟩

lemma isTUnit_neg {T : Finset (FinitePlace ℚ)} {q : ℚ} (hq : IsTUnit T q) : IsTUnit T (-q) :=
  ⟨neg_ne_zero.mpr hq.1, fun v hv => by rw [map_neg_eq_map]; exact hq.2 v hv⟩

lemma isTUnit_mul {T : Finset (FinitePlace ℚ)} {a b : ℚ} (ha : IsTUnit T a) (hb : IsTUnit T b) :
    IsTUnit T (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun v hv => by rw [map_mul, ha.2 v hv, hb.2 v hv, mul_one]⟩

lemma isTUnit_inv {T : Finset (FinitePlace ℚ)} {a : ℚ} (ha : IsTUnit T a) : IsTUnit T a⁻¹ :=
  ⟨inv_ne_zero ha.1, fun v hv => by rw [map_inv₀, ha.2 v hv, inv_one]⟩

lemma isTUnit_div {T : Finset (FinitePlace ℚ)} {a b : ℚ} (ha : IsTUnit T a) (hb : IsTUnit T b) :
    IsTUnit T (a / b) := by
  rw [div_eq_mul_inv]; exact isTUnit_mul ha (isTUnit_inv hb)

lemma isTUnit_mono {T₁ T₂ : Finset (FinitePlace ℚ)} (hsub : T₁ ⊆ T₂) {q : ℚ}
    (hq : IsTUnit T₁ q) : IsTUnit T₂ q :=
  ⟨hq.1, fun v hv => hq.2 v (fun hv1 => hv (hsub hv1))⟩

lemma isTUnit_of_dvd_int {T : Finset (FinitePlace ℚ)} {d z : ℤ} (hd : d ∣ z)
    (hz : IsTUnit T (z : ℚ)) : IsTUnit T (d : ℚ) := by
  rcases hd with ⟨k, rfl⟩
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0; apply hz.1; push_cast; rw [h0, zero_mul]
  refine ⟨hd0, fun v hv => ?_⟩
  have h1 : v (d : ℚ) * v (k : ℚ) = 1 := by
    rw [← map_mul]; simpa [Int.cast_mul] using hz.2 v hv
  have hd_le : v (d : ℚ) ≤ 1 := finitePlace_rat_int_le_one v d
  have hk_le : v (k : ℚ) ≤ 1 := finitePlace_rat_int_le_one v k
  have hd_nn : 0 ≤ v (d : ℚ) := apply_nonneg v _
  have hk_nn : 0 ≤ v (k : ℚ) := apply_nonneg v _
  nlinarith

lemma exists_finset_places_of_ne_zero (q : ℚ) (hq : q ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), IsTUnit T q := by
  have hfin := FinitePlace.hasFiniteMulSupport (K := ℚ) hq
  refine ⟨hfin.toFinset, hq, fun v hv => ?_⟩
  by_contra hne
  exact hv (hfin.mem_toFinset.mpr hne)

lemma exists_finset_places_of_finset {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), ∀ i ∈ s, IsTUnit T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨T₁, hT₁⟩ := exists_finset_places_of_ne_zero (f a) (hf a (Finset.mem_insert_self a s))
    obtain ⟨T₂, hT₂⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨T₁ ∪ T₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact isTUnit_mono Finset.subset_union_left hT₁
    · exact isTUnit_mono Finset.subset_union_right (hT₂ i his)

lemma exists_finset_places_of_nat_ne_zero (M : ℕ) (hM : M ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ),
      ∀ z : ℤ, z ≠ 0 → (∃ k : ℕ, z.natAbs ∣ M ^ k) → IsTUnit T (z : ℚ) := by
  obtain ⟨T, hT⟩ := exists_finset_places_of_ne_zero (M : ℚ) (Nat.cast_ne_zero.mpr hM)
  refine ⟨T, fun z hz ⟨k, hdvd⟩ => ?_⟩
  have hMk : IsTUnit T ((M ^ k : ℕ) : ℚ) := by
    refine ⟨by positivity, fun v hv => ?_⟩
    rw [Nat.cast_pow, map_pow, hT.2 v hv, one_pow]
  have hdvdZ : z ∣ ((M ^ k : ℕ) : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]; simpa using hdvd
  exact isTUnit_of_dvd_int hdvdZ (by simpa using hMk)

/-! ### 2. Primitive integer vectors and height computations over `ℚ` -/

/-- A vector `z : Fin r → ℤ` is primitive if `1` is an integer linear combination of its entries. -/
def IsPrimitive {r : ℕ} (z : Fin r → ℤ) : Prop :=
  ∃ a : Fin r → ℤ, ∑ i : Fin r, a i * z i = 1

lemma exists_gcd_bezout {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ (d : ℕ) (a : ι → ℤ), (∀ i ∈ s, (d : ℤ) ∣ f i) ∧ ∑ i ∈ s, a i * f i = (d : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, by simp, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨d, a, hdvd, hsum⟩ := ih
    let g : ℕ := Int.gcd (f x) (d : ℤ)
    have hbez : (g : ℤ) = f x * Int.gcdA (f x) (d : ℤ) + (d : ℤ) * Int.gcdB (f x) (d : ℤ) :=
      Int.gcd_eq_gcd_ab (f x) (d : ℤ)
    refine ⟨g, fun i => if i = x then Int.gcdA (f x) (d : ℤ) else Int.gcdB (f x) (d : ℤ) * a i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Int.gcd_dvd_left (f i) (d : ℤ)
      · exact dvd_trans (Int.gcd_dvd_right (f x) (d : ℤ)) (hdvd i his)
    · rw [Finset.sum_insert hx]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      have hrest : ∑ i ∈ s, (if i = x then Int.gcdA (f x) (d : ℤ) else Int.gcdB (f x) (d : ℤ) * a i) * f i =
          Int.gcdB (f x) (d : ℤ) * ∑ i ∈ s, a i * f i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ x := fun h => hx (h ▸ hi)
        rw [if_neg hne, mul_assoc]
      rw [hrest, hsum, hbez]; ring

lemma exists_primitive_of_int_vec {r : ℕ} (z : Fin r → ℤ) (hz : z ≠ 0) :
    ∃ (d : ℕ) (w : Fin r → ℤ), 1 ≤ d ∧ IsPrimitive w ∧ ∀ i, z i = (d : ℤ) * w i := by
  obtain ⟨d, a, hdvd, hsum⟩ := exists_gcd_bezout Finset.univ z
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    apply hz; funext i
    have h := hdvd i (Finset.mem_univ i)
    rw [hd0, Nat.cast_zero, zero_dvd_iff] at h
    exact h
  refine ⟨d, fun i => z i / (d : ℤ), hd_pos, ?_, fun i => (Int.mul_ediv_cancel' (hdvd i (Finset.mem_univ i))).symm⟩
  refine ⟨a, ?_⟩
  have hmul : (d : ℤ) * ∑ i : Fin r, a i * (z i / (d : ℤ)) = (d : ℤ) * 1 := by
    rw [Finset.mul_sum, mul_one]
    have heq : ∑ i : Fin r, (d : ℤ) * (a i * (z i / (d : ℤ))) = ∑ i : Fin r, a i * z i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv := Int.mul_ediv_cancel' (hdvd i (Finset.mem_univ i))
      calc (d : ℤ) * (a i * (z i / (d : ℤ))) = a i * ((d : ℤ) * (z i / (d : ℤ))) := by ring
        _ = a i * z i := by rw [hdiv]
    rw [heq, hsum]
  exact mul_left_cancel₀ (by positivity : (d : ℤ) ≠ 0) hmul

lemma exists_primitive_of_rat_vec {r : ℕ} (y : Fin r → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (w : Fin r → ℤ), c ≠ 0 ∧ IsPrimitive w ∧ ∀ i, (w i : ℚ) = c * y i := by
  let D : ℕ := ∏ i : Fin r, (y i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (y i).pos
  let z : Fin r → ℤ := fun i => (y i).num * ((D / (y i).den : ℕ) : ℤ)
  have hz_eq : ∀ i, (z i : ℚ) = (D : ℚ) * y i := by
    intro i
    dsimp [z]
    have hdvd : (y i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : ((D / (y i).den : ℕ) : ℚ) * ((y i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((y i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y i).den_nz
    push_cast
    calc ((y i).num : ℚ) * ((D / (y i).den : ℕ) : ℚ)
        = (((y i).num : ℚ) / ((y i).den : ℚ)) * (((D / (y i).den : ℕ) : ℚ) * ((y i).den : ℚ)) := by
          field_simp [hden_ne]
      _ = y i * (D : ℚ) := by rw [Rat.num_div_den, hmul]
      _ = (D : ℚ) * y i := mul_comm _ _
  have hz_ne : z ≠ 0 := by
    intro h0; apply hy; funext i
    have hi := hz_eq i; rw [h0, Pi.zero_apply, Int.cast_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  obtain ⟨d, w, hd_pos, hprim, hw⟩ := exists_primitive_of_int_vec z hz_ne
  refine ⟨(D : ℚ) / (d : ℚ), w, div_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne')
    (Nat.cast_ne_zero.mpr (by omega)), hprim, fun i => ?_⟩
  have hdi : (d : ℚ) * (w i : ℚ) = (D : ℚ) * y i := by
    rw [← hz_eq i, hw i]; push_cast; rfl
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd_ne]
  linarith

lemma finiteNorm_primitive {r : ℕ} [NeZero r] {z : Fin r → ℤ} (hprim : IsPrimitive z)
    (v : FinitePlace ℚ) :
    finiteNorm v (fun i => (z i : ℚ)) = 1 := by
  unfold finiteNorm
  apply le_antisymm
  · exact ciSup_le fun i => finitePlace_rat_int_le_one v (z i)
  · rcases hprim with ⟨a, ha⟩
    have h1 : (1 : ℝ) = v (∑ i : Fin r, (a i : ℚ) * (z i : ℚ)) := by
      have hq : (∑ i : Fin r, (a i : ℚ) * (z i : ℚ)) = 1 := by exact_mod_cast ha
      rw [hq, map_one]
    rw [h1]
    apply finitePlace_rat_sum_le v Finset.univ (fun i => (a i : ℚ) * (z i : ℚ))
      (⨆ i : Fin r, v (z i : ℚ))
    · intro i _
      rw [map_mul]
      calc v (a i : ℚ) * v (z i : ℚ) ≤ 1 * v (z i : ℚ) :=
            mul_le_mul_of_nonneg_right (finitePlace_rat_int_le_one v (a i)) (apply_nonneg v _)
        _ = v (z i : ℚ) := one_mul _
        _ ≤ ⨆ j : Fin r, v (z j : ℚ) := le_ciSup (Set.finite_range (fun j : Fin r => v (z j : ℚ))).bddAbove i
    · exact le_trans (apply_nonneg v _)
        (le_ciSup (Set.finite_range (fun j : Fin r => v (z j : ℚ))).bddAbove (0 : Fin r))

lemma infiniteNorm_rat {r : ℕ} (w : InfinitePlace ℚ) (x : Fin r → ℚ) :
    infiniteNorm w x = ⨆ i : Fin r, |(x i : ℝ)| := by
  unfold infiniteNorm
  congr 1; funext i; exact infinitePlace_rat_apply w (x i)

lemma relativeLogHeight_primitive {r : ℕ} [NeZero r] {z : Fin r → ℤ} (hprim : IsPrimitive z) :
    relativeLogHeight (fun i => (z i : ℚ)) = ⨆ i : Fin r, |(z i : ℝ)| := by
  unfold relativeLogHeight
  let w₀ : InfinitePlace ℚ := Classical.choice infinitePlace_rat_nonempty
  rw [prod_infinitePlace_rat _ w₀, infinitePlace_rat_mult_eq_one, pow_one, infiniteNorm_rat]
  have hfin : (∏ᶠ v : FinitePlace ℚ, finiteNorm v (fun i => (z i : ℚ))) = 1 := by
    simp [finiteNorm_primitive hprim]
  rw [hfin, mul_one]
  simp only [Rat.cast_intCast]

lemma affineHeight_primitive {r : ℕ} [NeZero r] {z : Fin r → ℤ} (hprim : IsPrimitive z) :
    affineHeight (fun i => (z i : ℚ)) = Real.log (⨆ i : Fin r, |(z i : ℝ)|) := by
  unfold affineHeight
  rw [relativeLogHeight_primitive hprim, Module.finrank_self, Nat.cast_one, div_one]

lemma primitive_ne_zero {r : ℕ} {z : Fin r → ℤ} (hprim : IsPrimitive z) : z ≠ 0 := by
  rintro rfl; rcases hprim with ⟨a, ha⟩; simp at ha

lemma primitive_sup_ge_one {r : ℕ} [NeZero r] {z : Fin r → ℤ} (hprim : IsPrimitive z) :
    (1 : ℝ) ≤ ⨆ i : Fin r, |(z i : ℝ)| := by
  have hne := primitive_ne_zero hprim
  have hex : ∃ i : Fin r, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact le_trans h1 (le_ciSup_fin (fun j : Fin r => |(z j : ℝ)|) i)

lemma relativeLogHeight_smul {r : ℕ} [NeZero r] {c : ℚ} (hc : c ≠ 0) {x : Fin r → ℚ} (hx : x ≠ 0) :
    relativeLogHeight (fun i => c * x i) = relativeLogHeight x := by
  unfold relativeLogHeight
  have hinf : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => c * x i) = w c * infiniteNorm w x := by
    intro w
    unfold infiniteNorm
    simp_rw [map_mul]
    exact (Real.mul_iSup_of_nonneg (apply_nonneg w c) _).symm
  have hfin : ∀ v : FinitePlace ℚ, finiteNorm v (fun i => c * x i) = v c * finiteNorm v x := by
    intro v
    unfold finiteNorm
    simp_rw [map_mul]
    exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm
  have hsupp_c : (fun v : FinitePlace ℚ => v c).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hc
  have hsupp_x : (fun v : FinitePlace ℚ => finiteNorm v x).HasFiniteMulSupport := by
    obtain ⟨c', w, hc', hprim, hw⟩ := exists_primitive_of_rat_vec x hx
    have heq : (fun v : FinitePlace ℚ => finiteNorm v x) = (fun v : FinitePlace ℚ => v c'⁻¹) := by
      funext v
      have hx_eq : x = fun i => c'⁻¹ * (w i : ℚ) := by
        funext i; rw [hw i, inv_mul_cancel_left₀ hc']
      rw [hx_eq]
      unfold finiteNorm
      simp_rw [map_mul]
      rw [← Real.mul_iSup_of_nonneg (apply_nonneg v c'⁻¹)]
      have h1 : (⨆ i : Fin r, v (w i : ℚ)) = 1 := finiteNorm_primitive hprim v
      rw [h1, mul_one]
    rw [heq]
    exact FinitePlace.hasFiniteMulSupport (inv_ne_zero hc')
  simp_rw [hinf, hfin, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib hsupp_c hsupp_x]
  have hpf := NumberField.prod_abs_eq_one (K := ℚ) hc
  calc (∏ w : InfinitePlace ℚ, w c ^ w.mult) * (∏ w : InfinitePlace ℚ, infiniteNorm w x ^ w.mult) *
        ((∏ᶠ v : FinitePlace ℚ, v c) * ∏ᶠ v : FinitePlace ℚ, finiteNorm v x)
      = ((∏ w : InfinitePlace ℚ, w c ^ w.mult) * ∏ᶠ v : FinitePlace ℚ, v c) *
        ((∏ w : InfinitePlace ℚ, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace ℚ, finiteNorm v x) := by ring
    _ = 1 * ((∏ w : InfinitePlace ℚ, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace ℚ, finiteNorm v x) := by rw [hpf]
    _ = _ := one_mul _

lemma affineHeight_smul {r : ℕ} [NeZero r] {c : ℚ} (hc : c ≠ 0) {x : Fin r → ℚ} (hx : x ≠ 0) :
    affineHeight (fun i => c * x i) = affineHeight x := by
  unfold affineHeight
  rw [relativeLogHeight_smul hc hx]

/-- Northcott property over `ℚ`: bounded affine height yields finitely many primitive integer
hyperplane vectors. -/
lemma exists_finset_int_of_affineHeight_le (r : ℕ) [NeZero r] (B : ℝ) :
    ∃ S : Finset (Fin r → ℤ),
      ∀ y : Fin r → ℚ, y ≠ 0 → affineHeight y ≤ B →
        ∃ z ∈ S, z ≠ 0 ∧ ∀ x : Fin r → ℚ, y ⬝ᵥ x = 0 ↔ (fun i => (z i : ℚ)) ⬝ᵥ x = 0 := by
  let M : ℤ := ⌈Real.exp B⌉
  let box : Finset (Fin r → ℤ) := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-M) M)
  refine ⟨box, fun y hy hB => ?_⟩
  obtain ⟨c, z, hc, hprim, hz⟩ := exists_primitive_of_rat_vec y hy
  have hz_eq : (fun i => (z i : ℚ)) = fun i => c * y i := funext hz
  have hh : affineHeight (fun i => (z i : ℚ)) ≤ B := by
    rw [hz_eq, affineHeight_smul hc hy]; exact hB
  rw [affineHeight_primitive hprim] at hh
  have hsup_pos : (0 : ℝ) < ⨆ i : Fin r, |(z i : ℝ)| :=
    lt_of_lt_of_le zero_lt_one (primitive_sup_ge_one hprim)
  have hsup_le : ⨆ i : Fin r, |(z i : ℝ)| ≤ Real.exp B := by
    rw [← Real.exp_log hsup_pos]; exact Real.exp_le_exp.mpr hh
  refine ⟨z, ?_, primitive_ne_zero hprim, fun x => ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : |(z i : ℝ)| ≤ (M : ℝ) :=
      le_trans (le_ciSup_fin (fun j : Fin r => |(z j : ℝ)|) i) (le_trans hsup_le (Int.le_ceil _))
    have hi' : |z i| ≤ M := by exact_mod_cast hi
    exact abs_le.mp hi'
  · have hdot : (fun i => (z i : ℚ)) ⬝ᵥ x = c * (y ⬝ᵥ x) := by
      simp only [dotProduct, hz, mul_assoc, Finset.mul_sum]
    rw [hdot, mul_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hc⟩

/-! ### 3. Linear forms and frames for `Alpoge.EffectiveSubspace` -/

/-- The `r + 1` linear forms over `ℚ`: form `0` is `x₀ + … + x_{r-1}`, and form `j + 1` is `x_j`. -/
def subspaceForms (r : ℕ) : Fin (r + 1) → Fin r → ℚ :=
  Fin.cases (fun _ => 1) (fun j => Pi.single j 1)

def frameStd (r : ℕ) : Fin r → Fin (r + 1) := Fin.succ

def frameReplace (r : ℕ) (j : Fin r) : Fin r → Fin (r + 1) :=
  fun i => if i = j then 0 else Fin.succ i

lemma subspaceForms_zero_dot {r : ℕ} (x : Fin r → ℚ) :
    subspaceForms r 0 ⬝ᵥ x = ∑ i : Fin r, x i := by
  simp [subspaceForms, dotProduct]

lemma subspaceForms_succ_dot {r : ℕ} (j : Fin r) (x : Fin r → ℚ) :
    subspaceForms r (Fin.succ j) ⬝ᵥ x = x j := by
  simp [subspaceForms, dotProduct, Pi.single_apply]

lemma linearIndependent_frameStd (r : ℕ) :
    LinearIndependent ℚ (fun i : Fin r => subspaceForms r (frameStd r i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg i
  simp [subspaceForms, frameStd, Pi.single_apply] at hi
  exact hi

lemma linearIndependent_frameReplace (r : ℕ) (j : Fin r) :
    LinearIndependent ℚ (fun i : Fin r => subspaceForms r (frameReplace r j i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hgj : g j = 0 := by
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hsum : ∑ i : Fin r, g i * subspaceForms r (frameReplace r j i) j = g j := by
      rw [Finset.sum_eq_single j]
      · simp [frameReplace, subspaceForms]
      · intro i _ hne
        simp [frameReplace, if_neg hne, subspaceForms, Pi.single_apply, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum] at hj; exact hj
  intro i
  by_cases hij : i = j
  · subst hij; exact hgj
  · have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hsum : ∑ k : Fin r, g k * subspaceForms r (frameReplace r j k) i = g j + g i := by
      have hpart : ∑ k : Fin r, g k * subspaceForms r (frameReplace r j k) i =
          g j * subspaceForms r (frameReplace r j j) i +
          ∑ k ∈ Finset.univ.erase j, g k * subspaceForms r (frameReplace r j k) i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [hpart]
      have h1 : g j * subspaceForms r (frameReplace r j j) i = g j := by
        simp [frameReplace, subspaceForms]
      have h2 : ∑ k ∈ Finset.univ.erase j, g k * subspaceForms r (frameReplace r j k) i = g i := by
        rw [Finset.sum_eq_single i]
        · simp [frameReplace, if_neg hij, subspaceForms, Pi.single_apply]
        · intro k hk hki
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [frameReplace, if_neg hkj, subspaceForms, Pi.single_apply, Ne.symm hki]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) h
      rw [h1, h2]
    rw [hsum, hgj, zero_add] at hi
    exact hi

/-! ### 4. Theorem U: Finiteness of non-degenerate `T`-unit equations -/

/-- Set of normalized non-degenerate `T`-unit solutions `∑ z_i = 0` with `z_0 = 1`. -/
def HomogSUnitSet (m : ℕ) (hm : 2 ≤ m) (T : Finset (FinitePlace ℚ)) : Set (Fin m → ℚ) :=
  {z : Fin m → ℚ |
    z ⟨0, by omega⟩ = 1 ∧
    (∀ i : Fin m, IsTUnit T (z i)) ∧
    (∑ i : Fin m, z i = 0) ∧
    (∀ s : Finset (Fin m), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, z i ≠ 0)}

/-- Helper: given a nonempty finite set of nonzero terms summing to zero, there is a minimal
nonempty subset whose sum is zero. -/
private lemma exists_minimal_zero_subsum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hs : s.Nonempty) (hsum : ∑ i ∈ s, f i = 0) :
    ∃ t : Finset ι, t ⊆ s ∧ t.Nonempty ∧ ∑ i ∈ t, f i = 0 ∧
      ∀ u : Finset ι, u ⊆ t → u.Nonempty → u ≠ t → ∑ i ∈ u, f i ≠ 0 := by
  classical
  have hP : ∃ k : ℕ, ∃ t : Finset ι, t.card = k ∧ t ⊆ s ∧ t.Nonempty ∧ ∑ i ∈ t, f i = 0 :=
    ⟨s.card, s, rfl, Finset.Subset.refl s, hs, hsum⟩
  let k₀ := Nat.find hP
  obtain ⟨t, ht_card, ht_sub, ht_ne, ht_sum⟩ := Nat.find_spec hP
  refine ⟨t, ht_sub, ht_ne, ht_sum, fun u hu_sub hu_ne hu_neq hu_sum => ?_⟩
  have hu_lt : u.card < k₀ := by
    dsimp [k₀]
    rw [← ht_card]
    exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hu_sub, hu_neq⟩)
  exact Nat.find_min hP hu_lt ⟨u, rfl, Finset.Subset.trans hu_sub ht_sub, hu_ne, hu_sum⟩

/-- Theorem U: for every `m ≥ 2` and finite set of finite places `T`, `HomogSUnitSet m hm T` is
finite. -/
theorem homog_sunit_finite :
    ∀ m : ℕ, ∀ (hm : 2 ≤ m) (T : Finset (FinitePlace ℚ)), (HomogSUnitSet m hm T).Finite := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm T
    by_cases hm2 : m = 2
    · -- Base case m = 2: z 0 = 1, z 0 + z 1 = 0 forces z 1 = -1
      subst hm2
      refine (Set.finite_singleton (fun i : Fin 2 => if i = 0 then (1 : ℚ) else -1)).subset ?_
      rintro z ⟨hz0, _, hsum, _⟩
      rw [Set.mem_singleton_iff]
      funext i
      fin_cases i
      · simpa using hz0
      · simp only [Fin.sum_univ_two] at hsum
        have hz0' : z 0 = 1 := hz0
        simp [Fin.mk_one]; linarith
    · -- Inductive step: m ≥ 3, so r := m - 1 ≥ 2
      have hm3 : 3 ≤ m := by omega
      let r : ℕ := m - 1
      have hr2 : 2 ≤ r := by omega
      have : NeZero r := ⟨by omega⟩
      have hm_eq : r + 1 = m := by omega
      -- Step A: Apply EffectiveSubspace to each primitive tuple via permutation + finite-place choice
      -- Reindex `Fin m` via `Fin (r + 1)`
      let eM : Fin (r + 1) ≃ Fin m := finCongr hm_eq
      -- For each `z ∈ HomogSUnitSet m hm T`, pick primitive integer `w : Fin (r + 1) → ℤ`
      -- maximizing `|w (Fin.last r)|` after swapping some `i₀ : Fin (r + 1)` with `Fin.last r`.
      -- Partition `HomogSUnitSet m hm T` by:
      --   1) `i₀ : Fin (r + 1)` (the max coordinate)
      --   2) `jF : T → Fin r` (the coordinate with `v (x (jF v)) = 1` for each `v ∈ T`)
      let Slice (i₀ : Fin (r + 1)) (jF : T → Fin r) : Set (Fin m → ℚ) :=
        {z ∈ HomogSUnitSet m hm T |
          ∃ (w : Fin (r + 1) → ℤ),
            IsPrimitive w ∧
            (∀ k : Fin (r + 1), IsTUnit T (w k : ℚ)) ∧
            (∑ k : Fin (r + 1), w k = 0) ∧
            (∀ k : Fin (r + 1), z (eM (Equiv.swap i₀ (Fin.last r) k)) =
              (w k : ℚ) / (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ)) ∧
            (∀ k : Fin (r + 1), |w k| ≤ |w (Fin.last r)|) ∧
            (∀ v : T, v.1 (w (Fin.castSucc (jF v)) : ℚ) = 1)}
      have hcover : HomogSUnitSet m hm T ⊆ ⋃ i₀ : Fin (r + 1), ⋃ jF : T → Fin r, Slice i₀ jF := by
        intro z hz
        rcases hz with ⟨hz0, hzU, hzSum, hzND⟩
        have hz_ne : (fun k : Fin (r + 1) => z (eM k)) ≠ 0 := by
          intro h0
          have := congrFun h0 (eM.symm ⟨0, by omega⟩)
          simp [hz0] at this
        obtain ⟨c, w₀, hc, hprim₀, hw₀⟩ := exists_primitive_of_rat_vec (fun k => z (eM k)) hz_ne
        -- Pick i₀ maximizing |w₀ i₀|
        obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun k : Fin (r + 1) => |w₀ k|)
          Finset.univ_nonempty
        let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap i₀ (Fin.last r)
        let w : Fin (r + 1) → ℤ := fun k => w₀ (σ k)
        have hprim : IsPrimitive w := by
          rcases hprim₀ with ⟨a, ha⟩
          refine ⟨fun k => a (σ k), ?_⟩
          simpa [w] using Equiv.sum_comp σ (fun k => a k * w₀ k) |>.trans ha
        have hw_sum : ∑ k : Fin (r + 1), w k = 0 := by
          have hq : (∑ k : Fin (r + 1), (w k : ℚ)) = 0 := by
            calc (∑ k : Fin (r + 1), (w k : ℚ))
                = ∑ k : Fin (r + 1), (w₀ k : ℚ) := Equiv.sum_comp σ (fun k => (w₀ k : ℚ))
              _ = ∑ k : Fin (r + 1), c * z (eM k) := Finset.sum_congr rfl fun k _ => hw₀ k
              _ = c * ∑ k : Fin (r + 1), z (eM k) := (Finset.mul_sum _ _ _).symm
              _ = c * ∑ i : Fin m, z i := by rw [Equiv.sum_comp eM z]
              _ = 0 := by rw [hzSum, mul_zero]
          exact_mod_cast hq
        have hw_unit : ∀ k : Fin (r + 1), IsTUnit T (w k : ℚ) := by
          -- Every w k = c * z (eM (σ k)); since w is primitive, c is a T-unit!
          -- Wait: w₀ is primitive, so c has finite-place norm 1 outside T?
          -- Check! For v ∉ T, v (z (eM k)) = 1 for all k, so finiteNorm v (w₀) = v c * 1 = v c.
          -- Since w₀ is primitive, finiteNorm v (w₀) = 1, hence v c = 1!
          have hc_unit : IsTUnit T c := by
            refine ⟨hc, fun v hv => ?_⟩
            have h1 : finiteNorm v (fun k => (w₀ k : ℚ)) = 1 := finiteNorm_primitive hprim₀ v
            have h2 : finiteNorm v (fun k => (w₀ k : ℚ)) = v c := by
              unfold finiteNorm
              simp_rw [hw₀, map_mul]
              have hzu : ∀ k : Fin (r + 1), v (z (eM k)) = 1 := fun k => (hzU (eM k)).2 v hv
              simp_rw [hzu, mul_one]
              exact ciSup_const
            linarith
          intro k
          have hwk : (w k : ℚ) = c * z (eM (σ k)) := hw₀ (σ k)
          rw [hwk]
          exact isTUnit_mul hc_unit (hzU (eM (σ k)))
        -- Drop last coordinate: x : Fin r → ℤ is ALSO primitive since w (last) = -∑ x
        let x : Fin r → ℤ := fun i => w (Fin.castSucc i)
        have hx_prim : IsPrimitive x := by
          rcases hprim with ⟨a, ha⟩
          rw [Fin.sum_univ_castSucc] at ha
          have hlast : w (Fin.last r) = -∑ i : Fin r, x i := by
            rw [Fin.sum_univ_castSucc] at hw_sum; linarith
          rw [hlast] at ha
          refine ⟨fun i => a (Fin.castSucc i) - a (Fin.last r), ?_⟩
          have heq : ∑ i : Fin r, (a (Fin.castSucc i) - a (Fin.last r)) * x i =
              (∑ i : Fin r, a (Fin.castSucc i) * x i) + a (Fin.last r) * (-∑ i : Fin r, x i) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
          rw [heq]; exact ha
        -- For every v : T, ⨆ i, v (x i) = 1, so some i achieves 1
        have hjF_ex : ∀ v : T, ∃ i : Fin r, v.1 (w (Fin.castSucc i) : ℚ) = 1 := by
          intro v
          have hsup := finiteNorm_primitive hx_prim v.1
          obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin r => v.1 (x i : ℚ))
            Finset.univ_nonempty
          refine ⟨i, le_antisymm (finitePlace_rat_int_le_one v.1 (x i)) ?_⟩
          rw [← hsup]
          exact ciSup_le fun j => hi j (Finset.mem_univ j)
        choose jF hjF using hjF_ex
        refine Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨jF, ⟨⟨hz0, hzU, hzSum, hzND⟩, w, hprim,
          hw_unit, hw_sum, ?_, ?_, hjF⟩⟩⟩
        · intro k
          have h1 : (w k : ℚ) = c * z (eM (σ k)) := hw₀ (σ k)
          have h2 : (w (σ (eM.symm ⟨0, by omega⟩)) : ℚ) = c := by
            have := hw₀ (σ (σ (eM.symm ⟨0, by omega⟩)))
            have hss : σ (σ (eM.symm ⟨0, by omega⟩)) = eM.symm ⟨0, by omega⟩ :=
              Equiv.swap_apply_self _ _ _
            rw [hss, Equiv.apply_symm_apply, hz0, mul_one] at this
            change (w₀ (σ (σ (eM.symm ⟨0, by omega⟩))) : ℚ) = c
            rw [hss]; exact this
          rw [h1, h2, mul_div_cancel_left₀ _ hc]
        · intro k
          dsimp [w, σ]
          rw [Equiv.swap_apply_right]
          exact hi₀_max (σ k) (Finset.mem_univ _)
      -- It suffices to prove each `Slice i₀ jF` is finite!
      refine (Set.finite_iUnion fun i₀ => Set.finite_iUnion fun jF => ?_).subset hcover
      -- Fix i₀ and jF
      let L := subspaceForms r
      let fI : InfinitePlace ℚ → Fin r → Fin (r + 1) := fun _ => frameStd r
      let fF : FinitePlace ℚ → Fin r → Fin (r + 1) :=
        fun v => if h : v ∈ T then frameReplace r (jF ⟨v, h⟩) else frameStd r
      have hFrames : Frames L T fI fF := by
        refine ⟨fun _ => linearIndependent_frameStd r, fun v hv => ?_⟩
        dsimp [fF]; rw [dif_pos hv]
        exact linearIndependent_frameReplace r (jF ⟨v, hv⟩)
      let B_thresh : ℝ :=
        (singleBound r (r + 1) (Module.finrank ℚ ℚ) 1 : ℝ) *
          (1 + listHeight L + Real.log |(NumberField.discr ℚ : ℝ)| +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
      let B_hyp : ℝ := (4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + listHeight L)
      obtain ⟨S_hyp, hS_hyp⟩ := exists_finset_int_of_affineHeight_le r B_hyp
      -- Split Slice into bounded-height part and hyperplane parts indexed by `c ∈ S_hyp`
      let SmallPart : Set (Fin m → ℚ) :=
        {z ∈ Slice i₀ jF |
          ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ ⌈Real.exp B_thresh⌉) ∧
            ∀ k : Fin (r + 1),
              let w : Fin (r + 1) → ℤ := Fin.lastCases (-∑ i, x i) x
              z (eM (Equiv.swap i₀ (Fin.last r) k)) =
                (w k : ℚ) / (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ)}
      let HypPart (c : Fin r → ℤ) : Set (Fin m → ℚ) :=
        {z ∈ Slice i₀ jF |
          c ≠ 0 ∧ ∃ w : Fin (r + 1) → ℤ,
            (∀ k, IsTUnit T (w k : ℚ)) ∧
            (∑ k, w k = 0) ∧
            (∀ k, z (eM (Equiv.swap i₀ (Fin.last r) k)) =
              (w k : ℚ) / (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ)) ∧
            (∑ i : Fin r, (c i : ℚ) * (w (Fin.castSucc i) : ℚ) = 0)}
      have hslice_sub : Slice i₀ jF ⊆ SmallPart ∪ ⋃ c ∈ S_hyp, HypPart c := by
        intro z hz
        rcases hz with ⟨hz_mem, w, hprim, hw_unit, hw_sum, hw_ratio, hw_max, hw_jF⟩
        let x : Fin r → ℤ := fun i => w (Fin.castSucc i)
        have hx_prim : IsPrimitive x := by
          rcases hprim with ⟨a, ha⟩
          rw [Fin.sum_univ_castSucc] at ha
          have hlast : w (Fin.last r) = -∑ i : Fin r, x i := by
            rw [Fin.sum_univ_castSucc] at hw_sum; linarith
          rw [hlast] at ha
          refine ⟨fun i => a (Fin.castSucc i) - a (Fin.last r), ?_⟩
          have heq : ∑ i : Fin r, (a (Fin.castSucc i) - a (Fin.last r)) * x i =
              (∑ i : Fin r, a (Fin.castSucc i) * x i) + a (Fin.last r) * (-∑ i : Fin r, x i) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
          rw [heq]; exact ha
        have hx_ne : (fun i => (x i : ℚ)) ≠ 0 := by
          intro h0; apply primitive_ne_zero hx_prim; funext i
          have : (x i : ℚ) = 0 := congrFun h0 i
          exact_mod_cast this
        have hlast_eq : w (Fin.last r) = -∑ i : Fin r, x i := by
          rw [Fin.sum_univ_castSucc] at hw_sum; linarith
        by_cases hlt : B_thresh < affineHeight (fun i => (x i : ℚ))
        · -- Large height: apply `Alpoge.EffectiveSubspace.statement`!
          right
          -- Compute leftHandSide ≤ H(x)^(-r - 1/2)
          let w₀ : InfinitePlace ℚ := Classical.choice infinitePlace_rat_nonempty
          let H : ℝ := ⨆ i : Fin r, |(x i : ℝ)|
          have hH_ge1 : (1 : ℝ) ≤ H := primitive_sup_ge_one hx_prim
          have hH_pos : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH_ge1
          have haff_x : affineHeight (fun i => (x i : ℚ)) = Real.log H :=
            affineHeight_primitive hx_prim
          have hlhs_le : leftHandSide L T fI fF (fun i => (x i : ℚ)) ≤
              Real.exp (-((r : ℝ) + 1 / ((1 : ℕ) + 1)) * (Module.finrank ℚ ℚ : ℝ) *
                affineHeight (fun i => (x i : ℚ))) := by
            unfold leftHandSide
            rw [prod_infinitePlace_rat _ w₀, infinitePlace_rat_mult_eq_one]
            simp_rw [pow_one, infiniteNorm_rat, finiteNorm_primitive hx_prim, div_one]
            have hinf_part : (∏ i : Fin r,
                w₀ (L (fI w₀ i) ⬝ᵥ fun i => (x i : ℚ)) / H) =
                (∏ i : Fin r, |(x i : ℝ)|) / H ^ r := by
              rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              congr 1; refine Finset.prod_congr rfl fun i _ => ?_
              rw [infinitePlace_rat_apply]
              dsimp [fI, L, frameStd]
              rw [subspaceForms_succ_dot]; simp
            have hfin_part : (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ fun i => (x i : ℚ))) =
                (∏ v ∈ T, v (w (Fin.last r) : ℚ)) * (∏ i : Fin r, ∏ v ∈ T, v (x i : ℚ)) := by
              have hper_v : ∀ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ fun k => (x k : ℚ)) =
                  v (w (Fin.last r) : ℚ) * ∏ i : Fin r, v (x i : ℚ) := by
                intro v hv
                let jv := jF ⟨v, hv⟩
                have hjv1 : v (x jv : ℚ) = 1 := hw_jF ⟨v, hv⟩
                have hprod_eq : ∏ i : Fin r, v (L (fF v i) ⬝ᵥ fun k => (x k : ℚ)) =
                    v (w (Fin.last r) : ℚ) * ∏ i ∈ Finset.univ.erase jv, v (x i : ℚ) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jv)]
                  congr 1
                  · dsimp [fF]; rw [dif_pos hv]
                    dsimp [L, frameReplace]; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), subspaceForms_zero_dot]
                    have hneg : (∑ i : Fin r, (x i : ℚ)) = -(w (Fin.last r) : ℚ) := by
                      rw [hlast_eq]; push_cast; ring
                    rw [hneg, map_neg_eq_map]
                  · refine Finset.prod_congr rfl fun i hi => ?_
                    have hne : i ≠ jv := (Finset.mem_erase.mp hi).1
                    dsimp [fF]; rw [dif_pos hv]
                    dsimp [L, frameReplace]; rw [if_neg hne, subspaceForms_succ_dot]
                rw [hprod_eq]
                congr 1
                rw [← Finset.mul_prod_erase Finset.univ (fun i => v (x i : ℚ)) (Finset.mem_univ jv),
                  hjv1, one_mul]
              calc ∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ fun i => (x i : ℚ))
                  = ∏ v ∈ T, (v (w (Fin.last r) : ℚ) * ∏ i : Fin r, v (x i : ℚ)) :=
                    Finset.prod_congr rfl hper_v
                _ = (∏ v ∈ T, v (w (Fin.last r) : ℚ)) * ∏ v ∈ T, ∏ i : Fin r, v (x i : ℚ) :=
                    Finset.prod_mul_distrib
                _ = (∏ v ∈ T, v (w (Fin.last r) : ℚ)) * ∏ i : Fin r, ∏ v ∈ T, v (x i : ℚ) := by
                    rw [Finset.prod_comm]
            have hinf_eq : (∏ i : Fin r, w₀
                (L (fI w₀ i) ⬝ᵥ fun k => (x k : ℚ)) / (⨆ k : Fin r, |((x k : ℚ) : ℝ)|)) =
                (∏ i : Fin r, |(x i : ℝ)|) / H ^ r := by
              have hH_eq : (⨆ k : Fin r, |((x k : ℚ) : ℝ)|) = H := by
                dsimp [H]; simp only [Rat.cast_intCast]
              rw [hH_eq]; exact hinf_part
            rw [hinf_eq, hfin_part]
            have hprod_x : (∏ i : Fin r, |(x i : ℝ)|) * (∏ i : Fin r, ∏ v ∈ T, v (x i : ℚ)) = 1 := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_eq_one
              intro i _
              simpa using isTUnit_prod_formula (hw_unit (Fin.castSucc i))
            have hprod_last : |(w (Fin.last r) : ℝ)| * (∏ v ∈ T, v (w (Fin.last r) : ℚ)) = 1 := by
              simpa using isTUnit_prod_formula (hw_unit (Fin.last r))
            have hlast_ge_H : H ≤ |(w (Fin.last r) : ℝ)| := by
              apply ciSup_le; intro i
              exact_mod_cast hw_max (Fin.castSucc i)
            have hlast_pos : (0 : ℝ) < |(w (Fin.last r) : ℝ)| := lt_of_lt_of_le hH_pos hlast_ge_H
            have hfin_last : (∏ v ∈ T, v (w (Fin.last r) : ℚ)) ≤ H⁻¹ := by
              have h1 : (∏ v ∈ T, v (w (Fin.last r) : ℚ)) = |(w (Fin.last r) : ℝ)|⁻¹ :=
                eq_inv_of_mul_eq_one_right hprod_last
              rw [h1]
              exact inv_anti₀ hH_pos hlast_ge_H
            have hsimp : (∏ i : Fin r, |(x i : ℝ)|) / H ^ r *
                ((∏ v ∈ T, v (w (Fin.last r) : ℚ)) * ∏ i : Fin r, ∏ v ∈ T, v (x i : ℚ)) =
                (∏ v ∈ T, v (w (Fin.last r) : ℚ)) / H ^ r := by
              calc _ = ((∏ i : Fin r, |(x i : ℝ)|) * (∏ i : Fin r, ∏ v ∈ T, v (x i : ℚ))) *
                        (∏ v ∈ T, v (w (Fin.last r) : ℚ)) / H ^ r := by ring
                _ = _ := by rw [hprod_x, one_mul]
            rw [hsimp, haff_x, Module.finrank_self, Nat.cast_one, mul_one]
            calc (∏ v ∈ T, v (w (Fin.last r) : ℚ)) / H ^ r
                ≤ H⁻¹ / H ^ r := div_le_div_of_nonneg_right hfin_last (by positivity)
              _ = Real.exp (-((r : ℝ) + 1) * Real.log H) := by
                  have h1 : Real.exp ((r : ℝ) * Real.log H) = H ^ r := by
                    rw [Real.exp_nat_mul, Real.exp_log hH_pos]
                  rw [neg_mul, Real.exp_neg, add_mul, one_mul, Real.exp_add, h1,
                    Real.exp_log hH_pos, mul_inv, div_eq_mul_inv, mul_comm]
              _ ≤ Real.exp (-((r : ℝ) + 1 / (1 + 1)) * Real.log H) := by
                  apply Real.exp_le_exp.mpr
                  have hlog_nn : 0 ≤ Real.log H := Real.log_nonneg hH_ge1
                  have hcoef : -((r : ℝ) + 1) ≤ -((r : ℝ) + 1 / (1 + 1)) := by norm_num
                  exact mul_le_mul_of_nonneg_right hcoef hlog_nn
          obtain ⟨y, hy_ne, hy_dot, hy_h⟩ :=
            Alpoge.EffectiveSubspace.statement r (r + 1) 1 ℚ L T fI fF hr2 hFrames
              (fun i => (x i : ℚ)) hx_ne hlhs_le hlt
          obtain ⟨c, hc_mem, hc_ne, hc_iff⟩ := hS_hyp y hy_ne hy_h
          refine Set.mem_iUnion₂.mpr ⟨c, hc_mem, ⟨hz_mem, w, hprim, hw_unit, hw_sum, hw_ratio, hw_max, hw_jF⟩,
            hc_ne, w, hw_unit, hw_sum, hw_ratio, ?_⟩
          exact (hc_iff (fun i => (x i : ℚ))).mp hy_dot
        · -- Bounded height: lies in SmallPart!
          left
          push Not at hlt
          rw [affineHeight_primitive hx_prim] at hlt
          have hH_pos : (0 : ℝ) < ⨆ i : Fin r, |(x i : ℝ)| :=
            lt_of_lt_of_le zero_lt_one (primitive_sup_ge_one hx_prim)
          have hH_le : ⨆ i : Fin r, |(x i : ℝ)| ≤ Real.exp B_thresh := by
            rw [← Real.exp_log hH_pos]; exact Real.exp_le_exp.mpr hlt
          refine ⟨⟨hz_mem, w, hprim, hw_unit, hw_sum, hw_ratio, hw_max, hw_jF⟩, x, fun i => ?_, fun k => ?_⟩
          · have hi : |(x i : ℝ)| ≤ (⌈Real.exp B_thresh⌉ : ℝ) :=
              le_trans (le_ciSup_fin (fun j : Fin r => |(x j : ℝ)|) i) (le_trans hH_le (Int.le_ceil _))
            exact_mod_cast hi
          · have hw_eq : w = Fin.lastCases (-∑ i, x i) x := by
              funext j
              refine Fin.lastCases ?_ ?_ j
              · simp [hlast_eq]
              · intro i; simp [x]
            rw [← hw_eq]
            exact hw_ratio k
      -- Prove `SmallPart` is finite and each `HypPart c` is finite
      refine (Set.Finite.union ?_ (S_hyp.finite_toSet.biUnion fun c _ => ?_)).subset hslice_sub
      · -- `SmallPart` is finite: parametrized by `x ∈ [-M, M]^r`
        let M : ℤ := ⌈Real.exp B_thresh⌉
        let box : Finset (Fin r → ℤ) := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-M) M)
        let mkZ : (Fin r → ℤ) → (Fin m → ℚ) := fun x j =>
          let w : Fin (r + 1) → ℤ := Fin.lastCases (-∑ i, x i) x
          let k : Fin (r + 1) := Equiv.swap i₀ (Fin.last r) (eM.symm j)
          (w k : ℚ) / (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ)
        refine ((box.finite_toSet).image mkZ).subset ?_
        rintro z ⟨_, x, hx_bd, hx_eq⟩
        refine ⟨x, ?_, ?_⟩
        · rw [Finset.mem_coe, Fintype.mem_piFinset]
          intro i; exact Finset.mem_Icc.mpr (abs_le.mp (hx_bd i))
        · funext j
          have h := hx_eq (Equiv.swap i₀ (Fin.last r) (eM.symm j))
          simp only [Equiv.swap_apply_self, Equiv.apply_symm_apply] at h
          exact h.symm
      · -- `HypPart c` is finite by IH!
        by_cases hc0 : c = 0
        · have hempty : HypPart c = ∅ := by
            ext z; simp [HypPart, hc0]
          rw [hempty]; exact Set.finite_empty
        · -- Partition `HypPart c` by a minimal nonempty `J ⊆ {i | c i ≠ 0}` with `∑ i ∈ J, c i * x i = 0`
          let suppC : Finset (Fin r) := Finset.univ.filter (fun i => c i ≠ 0)
          have hsuppC_ne : suppC.Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
            apply hc0; funext i
            by_contra hci
            have : i ∈ suppC := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
            rw [h] at this; exact Finset.notMem_empty i this
          let HypSub (J : Finset (Fin r)) : Set (Fin m → ℚ) :=
            {z ∈ HypPart c |
              J ⊆ suppC ∧ J.Nonempty ∧
              ∃ w : Fin (r + 1) → ℤ,
                (∀ k, IsTUnit T (w k : ℚ)) ∧
                (∑ k, w k = 0) ∧
                (∀ k, z (eM (Equiv.swap i₀ (Fin.last r) k)) =
                  (w k : ℚ) / (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ)) ∧
                (∑ i ∈ J, (c i : ℚ) * (w (Fin.castSucc i) : ℚ) = 0) ∧
                (∀ u : Finset (Fin r), u ⊆ J → u.Nonempty → u ≠ J →
                  ∑ i ∈ u, (c i : ℚ) * (w (Fin.castSucc i) : ℚ) ≠ 0)}
          have hhyp_cover : HypPart c ⊆ ⋃ J ∈ suppC.powerset, HypSub J := by
            intro z hz
            rcases hz with ⟨hz_slice, hc_ne, w, hw_unit, hw_sum, hw_ratio, hw_dot⟩
            have hsum_supp : ∑ i ∈ suppC, (c i : ℚ) * (w (Fin.castSucc i) : ℚ) = 0 := by
              rw [← hw_dot]
              refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
              simp only [suppC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
              simp [hi]
            obtain ⟨J, hJ_sub, hJ_ne, hJ_sum, hJ_min⟩ :=
              exists_minimal_zero_subsum suppC (fun i => (c i : ℚ) * (w (Fin.castSucc i) : ℚ))
                hsuppC_ne hsum_supp
            exact Set.mem_iUnion₂.mpr ⟨J, Finset.mem_powerset.mpr hJ_sub,
              ⟨hz_slice, hc_ne, w, hw_unit, hw_sum, hw_ratio, hw_dot⟩,
              hJ_sub, hJ_ne, w, hw_unit, hw_sum, hw_ratio, hJ_sum, hJ_min⟩
          refine (suppC.powerset.finite_toSet.biUnion fun J _ => ?_).subset hhyp_cover
          -- Fix `J ⊆ suppC`. If `J.card < 2`, `HypSub J` is empty!
          by_cases hJ2 : J.card < 2
          · have hempty : HypSub J = ∅ := by
              ext z; simp only [Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, hJ_sub, hJ_ne, w, hw_unit, _, _, hJ_sum, _⟩
              have hcard1 : J.card = 1 := by
                have := Finset.card_pos.mpr hJ_ne; omega
              obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard1
              rw [Finset.sum_singleton] at hJ_sum
              have hc_nz : (c j₀ : ℚ) ≠ 0 := by
                have := (Finset.mem_filter.mp (hJ_sub (Finset.mem_singleton_self j₀))).2
                exact_mod_cast this
              exact mul_ne_zero hc_nz (hw_unit (Fin.castSucc j₀)).1 hJ_sum
            rw [hempty]; exact Set.finite_empty
          · -- `2 ≤ J.card ≤ r < m`! Apply IH to `J` AND to the collapsed equation of length `m - J.card + 1 < m`!
            have hJ_ge2 : 2 ≤ J.card := by omega
            have hJ_le_r : J.card ≤ r := by
              calc J.card ≤ Finset.univ.card := Finset.card_le_univ J
                _ = r := Fintype.card_fin r
            have hJ_lt_m : J.card < m := by omega
            -- Adjoin finite places of `c i` (`i ∈ J`) to `T`
            by_cases hJsub : J ⊆ suppC
            · have hcJ_nz : ∀ i ∈ J, (c i : ℚ) ≠ 0 := fun i hi => by
                exact_mod_cast (Finset.mem_filter.mp (hJsub hi)).2
              obtain ⟨Tc, hTc⟩ := exists_finset_places_of_finset J (fun i => (c i : ℚ)) hcJ_nz
              let T₁ : Finset (FinitePlace ℚ) := T ∪ Tc
              -- Equivalence `eJ : Fin J.card ≃ J`
              let eJ : Fin J.card ≃ {i : Fin r // i ∈ J} := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
              let j₀ : Fin r := (eJ ⟨0, by omega⟩).1
              have hj₀_mem : j₀ ∈ J := (eJ ⟨0, by omega⟩).2
              -- By IH at `J.card < m`, `HomogSUnitSet J.card hJ_ge2 T₁` is FINITE!
              have hfin_J : (HomogSUnitSet J.card hJ_ge2 T₁).Finite := ih J.card hJ_lt_m hJ_ge2 T₁
              -- Every `z ∈ HypSub J` produces `u ∈ HomogSUnitSet J.card hJ_ge2 T₁` via
              -- `u a = (c (eJ a) * w (eJ a)) / (c j₀ * w j₀)`!
              let HypSubU (u : Fin J.card → ℚ) : Set (Fin m → ℚ) :=
                {z ∈ HypSub J |
                  ∃ w : Fin (r + 1) → ℤ,
                    (∀ k, IsTUnit T (w k : ℚ)) ∧
                    (∑ k, w k = 0) ∧
                    (∀ k, z (eM (Equiv.swap i₀ (Fin.last r) k)) =
                      (w k : ℚ) / (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ)) ∧
                    (∀ a : Fin J.card,
                      (w (Fin.castSucc (eJ a).1) : ℚ) =
                        ((c j₀ : ℚ) / (c (eJ a).1 : ℚ) * u a) * (w (Fin.castSucc j₀) : ℚ))}
              have hu_cover : HypSub J ⊆ ⋃ u ∈ HomogSUnitSet J.card hJ_ge2 T₁, HypSubU u := by
                intro z hz
                rcases hz with ⟨hz_hyp, _, hJ_ne, w, hw_unit, hw_sum, hw_ratio, hJ_sum, hJ_min⟩
                let u : Fin J.card → ℚ := fun a =>
                  ((c (eJ a).1 : ℚ) * (w (Fin.castSucc (eJ a).1) : ℚ)) /
                    ((c j₀ : ℚ) * (w (Fin.castSucc j₀) : ℚ))
                have hdenom_nz : (c j₀ : ℚ) * (w (Fin.castSucc j₀) : ℚ) ≠ 0 :=
                  mul_ne_zero (hcJ_nz j₀ hj₀_mem) (hw_unit (Fin.castSucc j₀)).1
                have hu_mem : u ∈ HomogSUnitSet J.card hJ_ge2 T₁ := by
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · dsimp [u, j₀]; exact div_self hdenom_nz
                  · intro a
                    apply isTUnit_div
                    · exact isTUnit_mul (isTUnit_mono Finset.subset_union_right (hTc _ (eJ a).2))
                        (isTUnit_mono Finset.subset_union_left (hw_unit _))
                    · exact isTUnit_mul (isTUnit_mono Finset.subset_union_right (hTc j₀ hj₀_mem))
                        (isTUnit_mono Finset.subset_union_left (hw_unit _))
                  · dsimp [u]
                    rw [← Finset.sum_div]
                    have hsum_eJ : ∑ a : Fin J.card, (c (eJ a).1 : ℚ) * (w (Fin.castSucc (eJ a).1) : ℚ) =
                        ∑ i ∈ J, (c i : ℚ) * (w (Fin.castSucc i) : ℚ) := by
                      rw [Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (c i.1 : ℚ) * (w (Fin.castSucc i.1) : ℚ)),
                        Finset.sum_coe_sort J (fun i => (c i : ℚ) * (w (Fin.castSucc i) : ℚ))]
                    rw [hsum_eJ, hJ_sum, zero_div]
                  · intro s hs_ne hs_neq
                    dsimp [u]
                    rw [← Finset.sum_div]
                    refine div_ne_zero ?_ hdenom_nz
                    let s' : Finset (Fin r) := s.image (fun a => (eJ a).1)
                    have hs'_sub : s' ⊆ J := by
                      intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (eJ a).2
                    have hs'_ne : s'.Nonempty := hs_ne.image _
                    have hs'_neq : s' ≠ J := by
                      intro heq
                      apply hs_neq
                      apply Finset.eq_univ_of_card
                      have hinj : Function.Injective (fun a : Fin J.card => (eJ a).1) :=
                        Subtype.val_injective.comp eJ.injective
                      have hcard := Finset.card_image_of_injective s hinj
                      rw [Fintype.card_fin]
                      have hcs : s'.card = s.card := hcard
                      rw [heq] at hcs; omega
                    have hsum_eq : ∑ a ∈ s, (c (eJ a).1 : ℚ) * (w (Fin.castSucc (eJ a).1) : ℚ) =
                        ∑ i ∈ s', (c i : ℚ) * (w (Fin.castSucc i) : ℚ) := by
                      symm
                      exact Finset.sum_image (fun a _ b _ h => eJ.injective (Subtype.ext h))
                    rw [hsum_eq]
                    exact hJ_min s' hs'_sub hs'_ne hs'_neq
                refine Set.mem_iUnion₂.mpr ⟨u, hu_mem, ⟨hz_hyp, hJsub, hJ_ne, w, hw_unit, hw_sum,
                  hw_ratio, hJ_sum, hJ_min⟩, w, hw_unit, hw_sum, hw_ratio, fun a => ?_⟩
                dsimp [u]
                have hca : (c (eJ a).1 : ℚ) ≠ 0 := hcJ_nz _ (eJ a).2
                have hcj : (c j₀ : ℚ) ≠ 0 := hcJ_nz j₀ hj₀_mem
                have hwj : (w (Fin.castSucc j₀) : ℚ) ≠ 0 := (hw_unit _).1
                field_simp [hca, hcj, hwj]
              refine (hfin_J.biUnion fun u _ => ?_).subset hu_cover
              -- Now fix `u`! Define `λ_a = (c j₀ / c (eJ a)) * u a` and `Λ = ∑ a, λ_a`.
              let lam : Fin J.card → ℚ := fun a => (c j₀ : ℚ) / (c (eJ a).1 : ℚ) * u a
              let Lam : ℚ := ∑ a : Fin J.card, lam a
              by_cases hLam0 : Lam = 0
              · -- If `Lam = 0`, then `∑ i ∈ J, w (castSucc i) = 0`, contradicting no vanishing proper subsum of `z`!
                have hempty : HypSubU u = ∅ := by
                  ext z; simp only [Set.mem_empty_iff_false, iff_false]
                  rintro ⟨⟨⟨⟨⟨hz0, hzU, hzSum, hzND⟩, _⟩, _, _, _, _, _, _⟩, _, hJ_ne, _, _, _, _, _, _⟩,
                    w, hw_unit, hw_sum, hw_ratio, hw_lam⟩
                  have hJ_wsum : ∑ i ∈ J, (w (Fin.castSucc i) : ℚ) = 0 := by
                    calc ∑ i ∈ J, (w (Fin.castSucc i) : ℚ)
                        = ∑ a : Fin J.card, (w (Fin.castSucc (eJ a).1) : ℚ) := by
                          rw [← Finset.sum_coe_sort J (fun i => (w (Fin.castSucc i) : ℚ)),
                            ← Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (w (Fin.castSucc i.1) : ℚ))]
                      _ = ∑ a : Fin J.card, lam a * (w (Fin.castSucc j₀) : ℚ) :=
                          Finset.sum_congr rfl fun a _ => hw_lam a
                      _ = Lam * (w (Fin.castSucc j₀) : ℚ) := (Finset.sum_mul _ _ _).symm
                      _ = 0 := by rw [hLam0, zero_mul]
                  -- Translate to a proper subsum of `z`!
                  let Jm : Finset (Fin m) := J.image (fun i => eM (Equiv.swap i₀ (Fin.last r) (Fin.castSucc i)))
                  have hJm_ne : Jm.Nonempty := hJ_ne.image _
                  have hJm_neq : Jm ≠ Finset.univ := by
                    intro heq
                    have hmem : eM (Equiv.swap i₀ (Fin.last r) (Fin.last r)) ∈ Jm := by
                      rw [heq]; exact Finset.mem_univ _
                    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
                    have h1 := (Equiv.swap i₀ (Fin.last r)).injective (eM.injective hi)
                    exact Fin.castSucc_ne_last i h1
                  have hJm_sum : ∑ j ∈ Jm, z j = 0 := by
                    have hinj : Function.Injective (fun i : Fin r =>
                        eM (Equiv.swap i₀ (Fin.last r) (Fin.castSucc i))) :=
                      eM.injective.comp ((Equiv.swap i₀ (Fin.last r)).injective.comp (Fin.castSucc_injective r))
                    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
                    have hsum_eq : ∑ i ∈ J, z (eM (Equiv.swap i₀ (Fin.last r) (Fin.castSucc i))) =
                        (∑ i ∈ J, (w (Fin.castSucc i) : ℚ)) /
                          (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ) := by
                      rw [Finset.sum_div]
                      exact Finset.sum_congr rfl fun i _ => hw_ratio (Fin.castSucc i)
                    rw [hsum_eq, hJ_wsum, zero_div]
                  exact hzND Jm hJm_ne hJm_neq hJm_sum
                rw [hempty]; exact Set.finite_empty
              · -- `Lam ≠ 0`! Collapse `J` into one term `Lam * w (castSucc j₀)` plus all `k ∉ J.image castSucc`!
                obtain ⟨TLam, hTLam⟩ := exists_finset_places_of_ne_zero Lam hLam0
                let T₂ : Finset (FinitePlace ℚ) := T ∪ TLam
                let J_cast : Finset (Fin (r + 1)) := J.image Fin.castSucc
                let Rest : Finset (Fin (r + 1)) := Finset.univ \ J_cast
                have hRest_last : Fin.last r ∈ Rest := by
                  rw [Finset.mem_sdiff]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  intro hmem
                  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
                  exact Fin.castSucc_ne_last i hi
                have hRest_card : Rest.card = r + 1 - J.card := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                    Finset.card_image_of_injective J (Fin.castSucc_injective r)]
                let m' : ℕ := Rest.card + 1
                have hm'_ge2 : 2 ≤ m' := by
                  have := Finset.card_pos.mpr ⟨Fin.last r, hRest_last⟩; omega
                have hm'_lt_m : m' < m := by omega
                -- By IH at `m' < m`, `HomogSUnitSet m' hm'_ge2 T₂` is FINITE!
                have hfin_m' : (HomogSUnitSet m' hm'_ge2 T₂).Finite := ih m' hm'_lt_m hm'_ge2 T₂
                -- Build equivalence `eRest : Fin Rest.card ≃ {k // k ∈ Rest}`
                let eRest : Fin Rest.card ≃ {k : Fin (r + 1) // k ∈ Rest} :=
                  (Fintype.equivFinOfCardEq (Fintype.card_coe Rest)).symm
                -- Map `v ∈ HomogSUnitSet m' hm'_ge2 T₂` (where coord 0 is the collapsed `J`-term,
                -- normalized by dividing by `Lam * w (castSucc j₀)`) back to `z : Fin m → ℚ`!
                -- Namely, given `v : Fin m' → ℚ`, define `w_norm : Fin (r + 1) → ℚ` by:
                --   if `k = castSucc i` with `i ∈ J`, `w_norm k = lam (eJ.symm ⟨i, hi⟩) / Lam`
                --   if `k ∈ Rest`, `w_norm k = v (Fin.succ (eRest.symm ⟨k, hk⟩))`
                -- Then `z (eM (σ k)) = w_norm k / w_norm (σ (eM.symm 0))`!
                let mkZ_from_v : (Fin m' → ℚ) → (Fin m → ℚ) := fun v j =>
                  let w_norm : Fin (r + 1) → ℚ := fun k =>
                    if hk : k ∈ Rest then
                      v ⟨(eRest.symm ⟨k, hk⟩).1 + 1, by have := (eRest.symm ⟨k, hk⟩).2; omega⟩
                    else
                      -- k = castSucc i with i ∈ J
                      if hkj : ∃ i : Fin r, i ∈ J ∧ Fin.castSucc i = k then
                        let i := Classical.choose hkj
                        have hi : i ∈ J := (Classical.choose_spec hkj).1
                        lam (eJ.symm ⟨i, hi⟩) / Lam
                      else 0
                  let k := Equiv.swap i₀ (Fin.last r) (eM.symm j)
                  let k₀ := Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)
                  w_norm k / w_norm k₀
                refine (hfin_m'.image mkZ_from_v).subset ?_
                rintro z ⟨⟨⟨⟨⟨hz0, hzU, hzSum, hzND⟩, _⟩, _, _, _, _, _, _⟩, _, hJ_ne, _, _, _, _, _, _⟩,
                  w, hw_unit, hw_sum, hw_ratio, hw_lam⟩
                -- Construct `v : Fin m' → ℚ` in `HomogSUnitSet m' hm'_ge2 T₂`
                let denom : ℚ := Lam * (w (Fin.castSucc j₀) : ℚ)
                have hdenom_nz : denom ≠ 0 := mul_ne_zero hLam0 (hw_unit _).1
                let v : Fin m' → ℚ := fun t =>
                  if ht : t.1 = 0 then 1
                  else (w (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1 : ℚ) / denom
                have hv_mem : v ∈ HomogSUnitSet m' hm'_ge2 T₂ := by
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · simp [v]
                  · intro t
                    by_cases ht : t.1 = 0
                    · simp only [v, ht, ↓reduceDIte]; exact isTUnit_one T₂
                    · simp only [v, ht, ↓reduceDIte]
                      apply isTUnit_div (isTUnit_mono Finset.subset_union_left (hw_unit _))
                      exact isTUnit_mul (isTUnit_mono Finset.subset_union_right hTLam)
                        (isTUnit_mono Finset.subset_union_left (hw_unit _))
                  · -- Sum of `v` is 0
                    have hsum_v : ∑ t : Fin m', v t =
                        1 + (∑ k ∈ Rest, (w k : ℚ)) / denom := by
                      have hsplit : ∑ t : Fin m', v t =
                          v 0 + ∑ a : Fin Rest.card, v a.succ :=
                        Fin.sum_univ_succ (f := v)
                      rw [hsplit]
                      have hv0 : v 0 = 1 := by simp [v]
                      rw [hv0, Finset.sum_div]
                      congr 1
                      calc ∑ a : Fin Rest.card, v a.succ
                          = ∑ a : Fin Rest.card, (w (eRest a).1 : ℚ) / denom := by
                            refine Finset.sum_congr rfl fun a _ => ?_
                            simp [v]
                        _ = ∑ k ∈ Rest, (w k : ℚ) / denom := by
                            rw [Equiv.sum_comp eRest (fun k : {x // x ∈ Rest} => (w k.1 : ℚ) / denom),
                              Finset.sum_coe_sort Rest (fun k => (w k : ℚ) / denom)]
                    rw [hsum_v]
                    have hJ_wsum : ∑ k ∈ J_cast, (w k : ℚ) = denom := by
                      dsimp [J_cast, denom, Lam]
                      rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective r h),
                        ← Finset.sum_coe_sort J (fun i => (w (Fin.castSucc i) : ℚ)),
                        ← Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (w (Fin.castSucc i.1) : ℚ)),
                        Finset.sum_mul]
                      exact Finset.sum_congr rfl fun a _ => hw_lam a
                    have htot : (∑ k ∈ Rest, (w k : ℚ)) + (∑ k ∈ J_cast, (w k : ℚ)) = 0 := by
                      have hdisj : Disjoint Rest J_cast := Finset.sdiff_disjoint
                      have hunion : Rest ∪ J_cast = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
                      rw [← Finset.sum_union hdisj, hunion]
                      exact_mod_cast hw_sum
                    rw [hJ_wsum] at htot
                    have hrest_eq : ∑ k ∈ Rest, (w k : ℚ) = -denom := by linarith
                    rw [hrest_eq, neg_div, div_self hdenom_nz]; ring
                  · -- No vanishing nonempty proper subsum of `v`!
                    intro s hs_ne hs_neq hs_sum
                    -- Lift `s` to a nonempty proper subset `K ⊆ Fin (r + 1)` with `∑ k ∈ K, w k = 0`!
                    let t₀ : Fin m' := ⟨0, by omega⟩
                    let sRest : Finset (Fin (r + 1)) :=
                      (s.erase t₀).image (fun t =>
                        if h : t.1 = 0 then Fin.last r
                        else (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1)
                    let K : Finset (Fin (r + 1)) := if t₀ ∈ s then J_cast ∪ sRest else sRest
                    have hsRest_sub : sRest ⊆ Rest := by
                      intro k hk
                      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
                      have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
                      rw [dif_neg ht0]; exact (eRest _).2
                    have hdisj_JR : Disjoint J_cast sRest :=
                      Disjoint.mono_right hsRest_sub Finset.disjoint_sdiff
                    have hsum_sRest : ∑ k ∈ sRest, (w k : ℚ) =
                        denom * ∑ t ∈ s.erase t₀, v t := by
                      have hinj : Set.InjOn (fun t : Fin m' =>
                          if h : t.1 = 0 then Fin.last r
                          else (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1) (s.erase t₀ : Set (Fin m')) := by
                        intro a ha b hb hab
                        have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
                        have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
                        simp only [ha0, hb0, ↓reduceDIte] at hab
                        have heq := eRest.injective (Subtype.ext hab)
                        have hval := congrArg Fin.val heq
                        dsimp at hval
                        exact Fin.ext (by omega)
                      rw [Finset.sum_image hinj, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun t ht => ?_
                      have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
                      simp only [v, ht0, ↓reduceDIte]
                      exact (mul_div_cancel₀ _ hdenom_nz).symm
                    have hJ_wsum : ∑ k ∈ J_cast, (w k : ℚ) = denom := by
                      dsimp [J_cast, denom, Lam]
                      rw [Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective r h),
                        ← Finset.sum_coe_sort J (fun i => (w (Fin.castSucc i) : ℚ)),
                        ← Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (w (Fin.castSucc i.1) : ℚ)),
                        Finset.sum_mul]
                      exact Finset.sum_congr rfl fun a _ => hw_lam a
                    have hK_sum : ∑ k ∈ K, (w k : ℚ) = 0 := by
                      dsimp [K]
                      by_cases ht0 : t₀ ∈ s
                      · rw [if_pos ht0, Finset.sum_union hdisj_JR, hJ_wsum, hsum_sRest]
                        have hs_split : ∑ t ∈ s, v t = 1 + ∑ t ∈ s.erase t₀, v t := by
                          have hv0 : v t₀ = 1 := by simp [v, t₀]
                          rw [← Finset.add_sum_erase s v ht0, hv0]
                        rw [hs_split] at hs_sum
                        have : ∑ t ∈ s.erase t₀, v t = -1 := by linarith
                        rw [this]; ring
                      · rw [if_neg ht0, hsum_sRest]
                        rw [Finset.erase_eq_of_notMem ht0, hs_sum, mul_zero]
                    have hK_ne : K.Nonempty := by
                      dsimp [K]
                      by_cases ht0 : t₀ ∈ s
                      · rw [if_pos ht0]
                        obtain ⟨j, hj⟩ := hJ_ne
                        exact ⟨Fin.castSucc j, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)⟩
                      · rw [if_neg ht0]
                        obtain ⟨t, ht⟩ := hs_ne
                        have hte : t ∈ s.erase t₀ := Finset.mem_erase.mpr ⟨fun h => ht0 (h ▸ ht), ht⟩
                        exact ⟨_, Finset.mem_image_of_mem _ hte⟩
                    have hK_neq : K ≠ Finset.univ := by
                      intro heq
                      -- Every element of `Fin m'` must lie in `s`!
                      apply hs_neq
                      ext t; simp only [Finset.mem_univ, iff_true]
                      by_cases ht : t.1 = 0
                      · have htt : t = t₀ := Fin.ext ht
                        rw [htt]
                        by_contra hnot
                        dsimp [K] at heq; rw [if_neg hnot] at heq
                        have hmem : Fin.castSucc j₀ ∈ sRest := heq ▸ Finset.mem_univ _
                        have hmemR : Fin.castSucc j₀ ∈ Rest := hsRest_sub hmem
                        rw [Finset.mem_sdiff] at hmemR
                        exact hmemR.2 (Finset.mem_image_of_mem _ hj₀_mem)
                      · let k := (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1
                        have hkR : k ∈ Rest := (eRest _).2
                        have hkK : k ∈ K := heq ▸ Finset.mem_univ k
                        have hksR : k ∈ sRest := by
                          dsimp [K] at hkK
                          by_cases ht0 : t₀ ∈ s
                          · rw [if_pos ht0, Finset.mem_union] at hkK
                            rcases hkK with hJ' | hR'
                            · exact absurd hJ' (Finset.mem_sdiff.mp hkR).2
                            · exact hR'
                          · rwa [if_neg ht0] at hkK
                        rcases Finset.mem_image.mp hksR with ⟨t', ht', heqk⟩
                        have ht'0 : t'.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht').1 (Fin.ext h)
                        rw [dif_neg ht'0] at heqk
                        have heq_idx := eRest.injective (Subtype.ext heqk)
                        have hval := congrArg Fin.val heq_idx
                        dsimp at hval
                        have htt' : t = t' := Fin.ext (by omega)
                        rw [htt']; exact (Finset.mem_erase.mp ht').2
                    -- Map `K` to `Km ⊆ Fin m` to contradict `hzND`!
                    let Km : Finset (Fin m) := K.image (fun k => eM (Equiv.swap i₀ (Fin.last r) k))
                    have hKm_ne : Km.Nonempty := hK_ne.image _
                    have hKm_neq : Km ≠ Finset.univ := by
                      intro heq; apply hK_neq
                      ext k; simp only [Finset.mem_univ, iff_true]
                      have hmem : eM (Equiv.swap i₀ (Fin.last r) k) ∈ Km := heq ▸ Finset.mem_univ _
                      rcases Finset.mem_image.mp hmem with ⟨k', hk', hkk'⟩
                      have heqk : k' = k := (Equiv.swap i₀ (Fin.last r)).injective (eM.injective hkk')
                      exact heqk ▸ hk'
                    have hKm_sum : ∑ j ∈ Km, z j = 0 := by
                      have hinj : Function.Injective (fun k : Fin (r + 1) =>
                          eM (Equiv.swap i₀ (Fin.last r) k)) :=
                        eM.injective.comp (Equiv.swap i₀ (Fin.last r)).injective
                      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
                      have h1 : ∑ k ∈ K, z (eM (Equiv.swap i₀ (Fin.last r) k)) =
                          (∑ k ∈ K, (w k : ℚ)) /
                            (w (Equiv.swap i₀ (Fin.last r) (eM.symm ⟨0, by omega⟩)) : ℚ) := by
                        rw [Finset.sum_div]
                        exact Finset.sum_congr rfl fun k _ => hw_ratio k
                      rw [h1, hK_sum, zero_div]
                    exact hzND Km hKm_ne hKm_neq hKm_sum
                -- Finally verify `mkZ_from_v v = z`!
                refine ⟨v, hv_mem, ?_⟩
                funext j
                dsimp [mkZ_from_v]
                have hw_norm_eq : ∀ k : Fin (r + 1),
                    (if hk : k ∈ Rest then
                      v ⟨(eRest.symm ⟨k, hk⟩).1 + 1, by have := (eRest.symm ⟨k, hk⟩).2; omega⟩
                    else
                      if hkj : ∃ i : Fin r, i ∈ J ∧ Fin.castSucc i = k then
                        lam (eJ.symm ⟨Classical.choose hkj, (Classical.choose_spec hkj).1⟩) / Lam
                      else 0) = (w k : ℚ) / denom := by
                  intro k
                  by_cases hk : k ∈ Rest
                  · rw [dif_pos hk]
                    simp [v]
                  · rw [dif_neg hk]
                    have hkJ : k ∈ J_cast := by
                      by_contra hnot
                      exact hk (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hnot⟩)
                    rcases Finset.mem_image.mp hkJ with ⟨i, hi, rfl⟩
                    have hkj : ∃ i' : Fin r, i' ∈ J ∧ Fin.castSucc i' = Fin.castSucc i := ⟨i, hi, rfl⟩
                    rw [dif_pos hkj]
                    have hi_eq : Classical.choose hkj = i :=
                      Fin.castSucc_injective r (Classical.choose_spec hkj).2
                    have hsub_eq : (⟨Classical.choose hkj, (Classical.choose_spec hkj).1⟩ : {x // x ∈ J}) =
                        ⟨i, hi⟩ := Subtype.ext hi_eq
                    rw [hsub_eq]
                    have hlam_i := hw_lam (eJ.symm ⟨i, hi⟩)
                    rw [Equiv.apply_symm_apply] at hlam_i
                    dsimp [denom]
                    rw [hlam_i]
                    have hwj : (w (Fin.castSucc j₀) : ℚ) ≠ 0 := (hw_unit _).1
                    dsimp [lam]
                    rw [Equiv.apply_symm_apply]
                    exact (mul_div_mul_right _ _ hwj).symm
                rw [hw_norm_eq, hw_norm_eq, div_div_div_cancel_right₀ hdenom_nz]
                have hrat := hw_ratio (Equiv.swap i₀ (Fin.last r) (eM.symm j))
                simp only [Equiv.swap_apply_self, Equiv.apply_symm_apply] at hrat
                exact hrat.symm
            · -- `¬ J ⊆ suppC`: `HypSub J` is empty!
              have hempty : HypSub J = ∅ := by
                ext z; simp only [Set.mem_empty_iff_false, iff_false]
                rintro ⟨_, hsub, _⟩; exact hJsub hsub
              rw [hempty]; exact Set.finite_empty

/-- Non-degenerate `T`-unit equation `z₁ + … + z_r = 1` has finitely many solutions. -/
theorem sunit_eq_finite (T : Finset (FinitePlace ℚ)) (r : ℕ) (hr : 1 ≤ r) :
    Set.Finite {z : Fin r → ℚ |
      (∀ i : Fin r, IsTUnit T (z i)) ∧
      (∑ i : Fin r, z i = 1) ∧
      (∀ s : Finset (Fin r), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, z i ≠ 0)} := by
  have hm : 2 ≤ r + 1 := by omega
  have hfin := homog_sunit_finite (r + 1) hm T
  let proj : (Fin (r + 1) → ℚ) → (Fin r → ℚ) := fun y i => -(y (Fin.succ i))
  refine (hfin.image proj).subset ?_
  rintro z ⟨hzU, hzSum, hzND⟩
  let y : Fin (r + 1) → ℚ := Fin.cons 1 (fun i => -z i)
  refine ⟨y, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [y]
  · intro j; refine Fin.cases ?_ ?_ j
    · simp [y]; exact isTUnit_one T
    · intro i; simp [y]; exact isTUnit_neg (hzU i)
  · rw [Fin.sum_univ_succ]; simp [y, Finset.sum_neg_distrib, hzSum]
  · intro s hs_ne hs_neq hs_sum
    by_cases h0 : (0 : Fin (r + 1)) ∈ s
    · -- Complement `sᶜ` doesn't contain `0`, is nonempty and proper in `Fin r`
      let s' : Finset (Fin r) := Finset.univ.filter (fun i => Fin.succ i ∉ s)
      have hs'_ne : s'.Nonempty := by
        have hc : sᶜ.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
          exact hs_neq h
        obtain ⟨k, hk⟩ := hc
        rw [Finset.mem_compl] at hk
        refine Fin.cases ?_ ?_ k hk
        · intro h0'; exact absurd h0 h0'
        · intro i hi; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hs'_neq : s' ≠ Finset.univ := by
        intro heq
        have htot : s = {0} := by
          ext k; refine Fin.cases ?_ ?_ k
          · simp [h0]
          · intro i; simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
            have : i ∈ s' := heq ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp this).2
        rw [htot, Finset.sum_singleton] at hs_sum
        simp [y] at hs_sum
      have hsum_s' : ∑ i ∈ s', z i = 0 := by
        have htot : ∑ k : Fin (r + 1), y k = 0 := by
          rw [Fin.sum_univ_succ]; simp [y, Finset.sum_neg_distrib, hzSum]
        have hcomp : ∑ k ∈ sᶜ, y k = 0 := by
          have := Finset.sum_add_sum_compl s y; linarith
        have heq_img : sᶜ = s'.image Fin.succ := by
          ext k; refine Fin.cases ?_ ?_ k
          · simp [h0]
          · intro i; simp [s', (Fin.succ_injective r).eq_iff]
        rw [heq_img, Finset.sum_image (fun a _ b _ h => Fin.succ_injective r h)] at hcomp
        simp only [y, Fin.cons_succ, Finset.sum_neg_distrib, neg_eq_zero] at hcomp
        exact hcomp
      exact hzND s' hs'_ne hs'_neq hsum_s'
    · let s' : Finset (Fin r) := Finset.univ.filter (fun i => Fin.succ i ∈ s)
      have heq_img : s = s'.image Fin.succ := by
        ext k; refine Fin.cases ?_ ?_ k
        · simp [h0]
        · intro i; simp [s', (Fin.succ_injective r).eq_iff]
      have hs'_ne : s'.Nonempty := by
        obtain ⟨k, hk⟩ := hs_ne
        rw [heq_img] at hk; rcases Finset.mem_image.mp hk with ⟨i, hi, _⟩; exact ⟨i, hi⟩
      have hs'_neq : s' ≠ Finset.univ := by
        intro heq
        rw [heq_img, heq, Finset.sum_image (fun a _ b _ h => Fin.succ_injective r h)] at hs_sum
        simp only [y, Fin.cons_succ, Finset.sum_neg_distrib, hzSum] at hs_sum
        norm_num at hs_sum
      rw [heq_img, Finset.sum_image (fun a _ b _ h => Fin.succ_injective r h)] at hs_sum
      simp only [y, Fin.cons_succ, Finset.sum_neg_distrib, neg_eq_zero] at hs_sum
      exact hzND s' hs'_ne hs'_neq hs_sum
  · funext i; simp [proj, y]

/-! ### 5. Theorem E (Evertse 1984): Lower bound on non-degenerate `T`-unit sums -/

/-- Helper: pigeonhole on an infinite sequence into a finite set. -/
private lemma exists_inf_subseq_of_finite {α : Type*} {S : Set α} (hS : S.Finite)
    (f : ℕ → α) (hf : ∀ n, f n ∈ S) :
    ∃ a ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = a := by
  have hne : ∃ a ∈ S, Set.Infinite {n : ℕ | f n = a} := by
    by_contra hall
    push Not at hall
    have hunion : (Set.univ : Set ℕ) = ⋃ a ∈ S, {n : ℕ | f n = a} := by
      ext n; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
      exact ⟨f n, hf n, rfl⟩
    have hfin : (Set.univ : Set ℕ).Finite := hunion ▸ hS.biUnion fun a ha => hall a ha
    exact Set.infinite_univ hfin
  obtain ⟨a, ha, hinf⟩ := hne
  exact ⟨a, ha, Nat.nth (fun n => f n = a), Nat.nth_strictMono hinf,
    fun n => Nat.nth_mem_of_infinite hinf n⟩

/-- Primitive version of Evertse 1984 over `ℚ`. -/
private theorem evertse_primitive :
    ∀ r : ℕ, ∀ (hr : 1 ≤ r) (T : Finset (FinitePlace ℚ)) (η : ℝ) (hη : 0 < η),
      ∃ C : ℝ, 0 < C ∧ ∀ x : Fin r → ℤ,
        IsPrimitive x →
        (∀ i : Fin r, IsTUnit T (x i : ℚ)) →
        (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, x i ≠ 0) →
        C * ((⨆ i : Fin r, |(x i : ℝ)|) ^ (1 - η)) ≤ |(∑ i : Fin r, (x i : ℝ))| := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr T η hη
    have : NeZero r := ⟨by omega⟩
    by_cases hr1 : r = 1
    · -- Base case r = 1: primitive x : Fin 1 → ℤ has |x 0| = 1!
      subst hr1
      refine ⟨1, one_pos, fun x hprim _ _ => ?_⟩
      have h1 : (⨆ i : Fin 1, |(x i : ℝ)|) = |(x 0 : ℝ)| := by simp
      rw [h1, Fin.sum_univ_one, one_mul]
      have hge1 : (1 : ℝ) ≤ |(x 0 : ℝ)| := by
        simpa [h1] using primitive_sup_ge_one hprim
      calc |(x 0 : ℝ)| ^ (1 - η) ≤ |(x 0 : ℝ)| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        _ = |(x 0 : ℝ)| := Real.rpow_one _
    · -- Inductive step: r ≥ 2
      have hr2 : 2 ≤ r := by omega
      by_contra hno
      push Not at hno
      -- For every k : ℕ, pick a counterexample x_k with C = 1 / (k + 1)
      have hex_seq : ∀ k : ℕ, ∃ x : Fin r → ℤ,
          IsPrimitive x ∧
          (∀ i : Fin r, IsTUnit T (x i : ℚ)) ∧
          (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, x i ≠ 0) ∧
          |(∑ i : Fin r, (x i : ℝ))| < (1 / ((k : ℝ) + 1)) * ((⨆ i : Fin r, |(x i : ℝ)|) ^ (1 - η)) :=
        fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
      choose seq hseq_prim hseq_unit hseq_nd hseq_lt using hex_seq
      -- Step 1: Heights H(seq k) → ∞
      have hH_unbdd : ∀ B : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, B < ⨆ i : Fin r, |(seq k i : ℝ)| := by
        intro B
        let B' : ℝ := max B 1
        let M_pow : ℝ := max (B' ^ (1 - η)) 1
        obtain ⟨K₀, hK₀⟩ := exists_nat_gt M_pow
        refine ⟨K₀, fun k hk => ?_⟩
        by_contra hle
        push Not at hle
        have hsum_ne : ∑ i : Fin r, seq k i ≠ 0 := hseq_nd k Finset.univ Finset.univ_nonempty
        have hsum_ge1 : (1 : ℝ) ≤ |(∑ i : Fin r, (seq k i : ℝ))| := by
          have : (1 : ℤ) ≤ |∑ i : Fin r, seq k i| := Int.one_le_abs hsum_ne
          exact_mod_cast this
        have hlt_k := hseq_lt k
        have hH_ge1 : (1 : ℝ) ≤ ⨆ i : Fin r, |(seq k i : ℝ)| := primitive_sup_ge_one (hseq_prim k)
        have hH_le_B' : (⨆ i : Fin r, |(seq k i : ℝ)|) ≤ B' := le_trans hle (le_max_left _ _)
        have hpow_le : (⨆ i : Fin r, |(seq k i : ℝ)|) ^ (1 - η) ≤ M_pow := by
          rcases le_or_gt 0 (1 - η) with h1 | h1
          · exact le_trans (Real.rpow_le_rpow (by positivity) hH_le_B' h1) (le_max_left _ _)
          · exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 h1.le) (le_max_right _ _)
        have hk_gt : M_pow < (k : ℝ) + 1 :=
          lt_of_lt_of_le hK₀ (by exact_mod_cast (by omega : K₀ ≤ k + 1))
        have hdiv_lt : (1 / ((k : ℝ) + 1)) * ((⨆ i : Fin r, |(seq k i : ℝ)|) ^ (1 - η)) < 1 := by
          rw [one_div, inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_one]
          exact lt_of_le_of_lt hpow_le hk_gt
        linarith
      -- Step 2: Pick n : ℕ with 1 / (n + 1) ≤ η, and pass to a subsequence where max is at index i₀
      obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ η := by
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
        refine ⟨n, ?_⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1 := (div_lt_iff₀ hη).mp hn
        linarith
      -- For each k, pick i_max k achieving max |seq k i|
      have hex_max : ∀ k : ℕ, ∃ i₀ : Fin r, ∀ i : Fin r, |seq k i| ≤ |seq k i₀| := fun k => by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin r => |seq k i|)
          Finset.univ_nonempty
        exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
      choose imax himax using hex_max
      obtain ⟨i₀, _, φ₁, hφ₁_mono, hφ₁_eq⟩ :=
        exists_inf_subseq_of_finite (Set.finite_univ : (Set.univ : Set (Fin r)).Finite)
          imax (fun _ => Set.mem_univ _)
      -- Apply EffectiveSubspace to `seq (φ₁ k)` for all sufficiently large k!
      let L := subspaceForms r
      let fI : InfinitePlace ℚ → Fin r → Fin (r + 1) := fun _ => frameReplace r i₀
      let fF : FinitePlace ℚ → Fin r → Fin (r + 1) := fun _ => frameStd r
      have hFrames : Frames L T fI fF :=
        ⟨fun _ => linearIndependent_frameReplace r i₀, fun _ _ => linearIndependent_frameStd r⟩
      let B_thresh : ℝ :=
        (singleBound r (r + 1) (Module.finrank ℚ ℚ) n : ℝ) *
          (1 + listHeight L + Real.log |(NumberField.discr ℚ : ℝ)| +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
      let B_hyp : ℝ := (4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + listHeight L)
      obtain ⟨S_hyp, hS_hyp⟩ := exists_finset_int_of_affineHeight_le r B_hyp
      obtain ⟨K₁, hK₁⟩ := hH_unbdd (Real.exp B_thresh)
      -- For every k ≥ K₁, `seq (φ₁ k)` lies in a hyperplane `c ∈ S_hyp` (`c ≠ 0`)!
      have hex_hyp : ∀ k : ℕ, ∃ c : Fin r → ℤ, c ∈ S_hyp ∧ c ≠ 0 ∧
          ∑ i : Fin r, (c i : ℚ) * (seq (φ₁ (k + K₁)) i : ℚ) = 0 := by
        intro k
        let m : ℕ := φ₁ (k + K₁)
        have hm_ge : K₁ ≤ m := le_trans (Nat.le_add_left K₁ k) (hφ₁_mono.id_le (k + K₁))
        have hprim := hseq_prim m
        have hunit := hseq_unit m
        let H : ℝ := ⨆ i : Fin r, |(seq m i : ℝ)|
        have hH_gt : Real.exp B_thresh < H := hK₁ m hm_ge
        have hH_ge1 : (1 : ℝ) ≤ H := primitive_sup_ge_one hprim
        have hH_pos : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH_ge1
        have hlt_aff : B_thresh < affineHeight (fun i => (seq m i : ℚ)) := by
          rw [affineHeight_primitive hprim, Real.lt_log_iff_exp_lt hH_pos]
          exact hH_gt
        have hne_q : (fun i => (seq m i : ℚ)) ≠ 0 := by
          intro h0; apply primitive_ne_zero hprim; funext i
          have : (seq m i : ℚ) = 0 := congrFun h0 i
          exact_mod_cast this
        have hi₀_eq : |(seq m i₀ : ℝ)| = H := by
          apply le_antisymm (le_ciSup_fin (fun j : Fin r => |(seq m j : ℝ)|) i₀)
          apply ciSup_le; intro i
          have := himax m i; rw [hφ₁_eq (k + K₁)] at this
          exact_mod_cast this
        have hlhs_le : leftHandSide L T fI fF (fun i => (seq m i : ℚ)) ≤
            Real.exp (-((r : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ ℚ : ℝ) *
              affineHeight (fun i => (seq m i : ℚ))) := by
          unfold leftHandSide
          let w₀ : InfinitePlace ℚ := Classical.choice infinitePlace_rat_nonempty
          rw [prod_infinitePlace_rat _ w₀, infinitePlace_rat_mult_eq_one]
          simp_rw [pow_one, infiniteNorm_rat, finiteNorm_primitive hprim, div_one]
          have hH_eq : (⨆ j : Fin r, |((seq m j : ℚ) : ℝ)|) = H := by
            dsimp [H]; simp only [Rat.cast_intCast]
          rw [hH_eq]
          have hinf_part : (∏ i : Fin r,
              w₀ (L (fI w₀ i) ⬝ᵥ fun j => (seq m j : ℚ)) / H) =
              (|(∑ i : Fin r, (seq m i : ℝ))| * ∏ i ∈ Finset.univ.erase i₀, |(seq m i : ℝ)|) / H ^ r := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
            congr 1
            · rw [infinitePlace_rat_apply]
              dsimp [fI, L, frameReplace]; rw [if_pos rfl, subspaceForms_zero_dot]; simp
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
              rw [infinitePlace_rat_apply]
              dsimp [fI, L, frameReplace]; rw [if_neg hne, subspaceForms_succ_dot]; simp
          have hfin_part : (∏ v ∈ T, ∏ i : Fin r, v (L (fF v i) ⬝ᵥ fun j => (seq m j : ℚ))) =
              (∏ v ∈ T, v (seq m i₀ : ℚ)) *
                (∏ i ∈ Finset.univ.erase i₀, ∏ v ∈ T, v (seq m i : ℚ)) := by
            rw [Finset.prod_comm (s := T) (t := Finset.univ)]
            have h1 : ∀ i : Fin r, ∏ v ∈ T, v (L (fF v i) ⬝ᵥ fun j => (seq m j : ℚ)) =
                ∏ v ∈ T, v (seq m i : ℚ) := fun i =>
              Finset.prod_congr rfl fun v _ => by
                dsimp [fF, L, frameStd]; rw [subspaceForms_succ_dot]
            simp_rw [h1]
            exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)).symm
          rw [hinf_part, hfin_part]
          have hprod_rest : (∏ i ∈ Finset.univ.erase i₀, |(seq m i : ℝ)|) *
              (∏ i ∈ Finset.univ.erase i₀, ∏ v ∈ T, v (seq m i : ℚ)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one
            intro i _
            simpa using isTUnit_prod_formula (hunit i)
          have hprod_i0 : H * (∏ v ∈ T, v (seq m i₀ : ℚ)) = 1 := by
            rw [← hi₀_eq]; simpa using isTUnit_prod_formula (hunit i₀)
          have hfin_i0 : (∏ v ∈ T, v (seq m i₀ : ℚ)) = H⁻¹ := eq_inv_of_mul_eq_one_right hprod_i0
          have hsimp : (|(∑ i : Fin r, (seq m i : ℝ))| * ∏ i ∈ Finset.univ.erase i₀, |(seq m i : ℝ)|) /
              H ^ r * ((∏ v ∈ T, v (seq m i₀ : ℚ)) * ∏ i ∈ Finset.univ.erase i₀, ∏ v ∈ T, v (seq m i : ℚ)) =
              |(∑ i : Fin r, (seq m i : ℝ))| * H⁻¹ / H ^ r := by
            calc _ = |(∑ i : Fin r, (seq m i : ℝ))| *
                      ((∏ i ∈ Finset.univ.erase i₀, |(seq m i : ℝ)|) *
                        (∏ i ∈ Finset.univ.erase i₀, ∏ v ∈ T, v (seq m i : ℚ))) *
                      (∏ v ∈ T, v (seq m i₀ : ℚ)) / H ^ r := by ring
              _ = _ := by rw [hprod_rest, mul_one, hfin_i0]
          rw [hsimp, affineHeight_primitive hprim, Module.finrank_self, Nat.cast_one, mul_one]
          have hsum_bd : |(∑ i : Fin r, (seq m i : ℝ))| ≤ H ^ (1 - η) := by
            have h1 := hseq_lt m
            have hcoef : (1 / ((m : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            have hpow_nn : 0 ≤ H ^ (1 - η) := Real.rpow_nonneg hH_pos.le _
            calc |(∑ i : Fin r, (seq m i : ℝ))|
                ≤ (1 / ((m : ℝ) + 1)) * H ^ (1 - η) := h1.le
              _ ≤ 1 * H ^ (1 - η) := mul_le_mul_of_nonneg_right hcoef hpow_nn
              _ = H ^ (1 - η) := one_mul _
          have hrhs_eq : Real.exp (-((r : ℝ) + 1 / ((n : ℝ) + 1)) * Real.log H) =
              H ^ (-((r : ℝ) + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_def_of_pos hH_pos, mul_comm]
          rw [hrhs_eq]
          calc |(∑ i : Fin r, (seq m i : ℝ))| * H⁻¹ / H ^ r
              ≤ H ^ (1 - η) * H⁻¹ / H ^ r := by
                apply div_le_div_of_nonneg_right
                · exact mul_le_mul_of_nonneg_right hsum_bd (by positivity)
                · positivity
            _ = H ^ (-(r : ℝ) - η) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one H, ← Real.rpow_natCast H r,
                  ← Real.rpow_neg hH_pos.le (r : ℝ), ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
                congr 1; ring
            _ ≤ H ^ (-((r : ℝ) + 1 / ((n : ℝ) + 1))) :=
                Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith)
        obtain ⟨y, hy_ne, hy_dot, hy_h⟩ :=
          Alpoge.EffectiveSubspace.statement r (r + 1) n ℚ L T fI fF hr2 hFrames
            (fun i => (seq m i : ℚ)) hne_q hlhs_le hlt_aff
        obtain ⟨c, hc_mem, hc_ne, hc_iff⟩ := hS_hyp y hy_ne hy_h
        exact ⟨c, hc_mem, hc_ne, (hc_iff _).mp hy_dot⟩
      choose c_seq hc_mem hc_ne hc_dot using hex_hyp
      -- Pigeonhole on `c ∈ S_hyp`
      obtain ⟨c, hc_in, φ₂, hφ₂_mono, hφ₂_eq⟩ :=
        exists_inf_subseq_of_finite S_hyp.finite_toSet c_seq hc_mem
      have hc0_ne : c ≠ 0 := hφ₂_eq 0 ▸ hc_ne (φ₂ 0)
      let ψ : ℕ → ℕ := fun k => φ₁ (φ₂ k + K₁)
      have hψ_mono : StrictMono ψ :=
        hφ₁_mono.comp (fun a b hab => Nat.add_lt_add_right (hφ₂_mono hab) K₁)
      have hψ_dot : ∀ k : ℕ, ∑ i : Fin r, (c i : ℚ) * (seq (ψ k) i : ℚ) = 0 := fun k => by
        have h := hc_dot (φ₂ k)
        rwa [hφ₂_eq k] at h
      -- Pigeonhole on minimal nonempty `J ⊆ suppC` with `∑ i ∈ J, c i * seq (ψ k) i = 0`
      let suppC : Finset (Fin r) := Finset.univ.filter (fun i => c i ≠ 0)
      have hsuppC_ne : suppC.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hc0_ne; funext i; by_contra hci
        have : i ∈ suppC := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
        rw [h] at this; exact Finset.notMem_empty i this
      have hex_J : ∀ k : ℕ, ∃ J ∈ suppC.powerset, J.Nonempty ∧
          (∑ i ∈ J, (c i : ℚ) * (seq (ψ k) i : ℚ) = 0) ∧
          (∀ u : Finset (Fin r), u ⊆ J → u.Nonempty → u ≠ J →
            ∑ i ∈ u, (c i : ℚ) * (seq (ψ k) i : ℚ) ≠ 0) := by
        intro k
        have hsum_supp : ∑ i ∈ suppC, (c i : ℚ) * (seq (ψ k) i : ℚ) = 0 := by
          rw [← hψ_dot k]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          simp only [suppC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          simp [hi]
        obtain ⟨J, hJ_sub, hJ_ne, hJ_sum, hJ_min⟩ :=
          exists_minimal_zero_subsum suppC (fun i => (c i : ℚ) * (seq (ψ k) i : ℚ))
            hsuppC_ne hsum_supp
        exact ⟨J, Finset.mem_powerset.mpr hJ_sub, hJ_ne, hJ_sum, hJ_min⟩
      choose J_seq hJ_mem hJ_ne hJ_sum hJ_min using hex_J
      obtain ⟨J, hJ_in, φ₃, hφ₃_mono, hφ₃_eq⟩ :=
        exists_inf_subseq_of_finite suppC.powerset.finite_toSet J_seq hJ_mem
      let τ : ℕ → ℕ := fun k => ψ (φ₃ k)
      have hτ_mono : StrictMono τ := hψ_mono.comp hφ₃_mono
      have hJ_sub : J ⊆ suppC := Finset.mem_powerset.mp hJ_in
      have hJ_nonempty : J.Nonempty := hφ₃_eq 0 ▸ hJ_ne (φ₃ 0)
      have hJ_card_ge2 : 2 ≤ J.card := by
        by_contra hlt
        have h1 : J.card = 1 := by have := Finset.card_pos.mpr hJ_nonempty; omega
        obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp h1
        have hs0 := hJ_sum (φ₃ 0)
        rw [hφ₃_eq 0, hj₀_eq, Finset.sum_singleton] at hs0
        have hc_nz : (c j₀ : ℚ) ≠ 0 := by
          have : j₀ ∈ suppC := hJ_sub (hj₀_eq ▸ Finset.mem_singleton_self j₀)
          exact_mod_cast (Finset.mem_filter.mp this).2
        exact mul_ne_zero hc_nz (hseq_unit (τ 0) j₀).1 hs0
      -- Apply Theorem U (`homog_sunit_finite J.card`) to fix the ratios on `J`!
      have hcJ_nz : ∀ i ∈ J, (c i : ℚ) ≠ 0 := fun i hi => by
        exact_mod_cast (Finset.mem_filter.mp (hJ_sub hi)).2
      obtain ⟨Tc, hTc⟩ := exists_finset_places_of_finset J (fun i => (c i : ℚ)) hcJ_nz
      let T₁ : Finset (FinitePlace ℚ) := T ∪ Tc
      let eJ : Fin J.card ≃ {i : Fin r // i ∈ J} := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
      let j₀ : Fin r := (eJ ⟨0, by omega⟩).1
      have hj₀_mem : j₀ ∈ J := (eJ ⟨0, by omega⟩).2
      let u_seq : ℕ → (Fin J.card → ℚ) := fun k a =>
        ((c (eJ a).1 : ℚ) * (seq (τ k) (eJ a).1 : ℚ)) /
          ((c j₀ : ℚ) * (seq (τ k) j₀ : ℚ))
      have hu_mem : ∀ k : ℕ, u_seq k ∈ HomogSUnitSet J.card hJ_card_ge2 T₁ := by
        intro k
        have hdenom_nz : (c j₀ : ℚ) * (seq (τ k) j₀ : ℚ) ≠ 0 :=
          mul_ne_zero (hcJ_nz j₀ hj₀_mem) (hseq_unit (τ k) j₀).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp [u_seq, j₀]; exact div_self hdenom_nz
        · intro a
          apply isTUnit_div
          · exact isTUnit_mul (isTUnit_mono Finset.subset_union_right (hTc _ (eJ a).2))
              (isTUnit_mono Finset.subset_union_left (hseq_unit (τ k) _))
          · exact isTUnit_mul (isTUnit_mono Finset.subset_union_right (hTc j₀ hj₀_mem))
              (isTUnit_mono Finset.subset_union_left (hseq_unit (τ k) _))
        · dsimp [u_seq]
          rw [← Finset.sum_div]
          have hsum_eJ : ∑ a : Fin J.card, (c (eJ a).1 : ℚ) * (seq (τ k) (eJ a).1 : ℚ) =
              ∑ i ∈ J, (c i : ℚ) * (seq (τ k) i : ℚ) := by
            rw [Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (c i.1 : ℚ) * (seq (τ k) i.1 : ℚ)),
              Finset.sum_coe_sort J (fun i => (c i : ℚ) * (seq (τ k) i : ℚ))]
          have hsk := hJ_sum (φ₃ k); rw [hφ₃_eq k] at hsk
          rw [hsum_eJ, hsk, zero_div]
        · intro s hs_ne hs_neq
          dsimp [u_seq]
          rw [← Finset.sum_div]
          refine div_ne_zero ?_ hdenom_nz
          let s' : Finset (Fin r) := s.image (fun a => (eJ a).1)
          have hs'_sub : s' ⊆ J := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (eJ a).2
          have hs'_ne : s'.Nonempty := hs_ne.image _
          have hs'_neq : s' ≠ J := by
            intro heq; apply hs_neq
            apply Finset.eq_univ_of_card
            have hinj : Function.Injective (fun a : Fin J.card => (eJ a).1) :=
              Subtype.val_injective.comp eJ.injective
            have hcard : s'.card = s.card := Finset.card_image_of_injective s hinj
            rw [heq] at hcard
            rw [Fintype.card_fin]; exact hcard.symm
          have hsum_eq : ∑ a ∈ s, (c (eJ a).1 : ℚ) * (seq (τ k) (eJ a).1 : ℚ) =
              ∑ i ∈ s', (c i : ℚ) * (seq (τ k) i : ℚ) := by
            symm; exact Finset.sum_image (fun a _ b _ h => eJ.injective (Subtype.ext h))
          rw [hsum_eq]
          have hmk := hJ_min (φ₃ k); rw [hφ₃_eq k] at hmk
          exact hmk s' hs'_sub hs'_ne hs'_neq
      obtain ⟨u, _, φ₄, hφ₄_mono, hφ₄_eq⟩ :=
        exists_inf_subseq_of_finite (homog_sunit_finite J.card hJ_card_ge2 T₁) u_seq hu_mem
      let ρ : ℕ → ℕ := fun k => τ (φ₄ k)
      have hρ_mono : StrictMono ρ := hτ_mono.comp hφ₄_mono
      -- Fixed ratios `lam : Fin J.card → ℚ` with `seq (ρ k) (eJ a) = lam a * seq (ρ k) j₀`
      let lam : Fin J.card → ℚ := fun a => (c j₀ : ℚ) / (c (eJ a).1 : ℚ) * u a
      have hlam_eq : ∀ k (a : Fin J.card),
          (seq (ρ k) (eJ a).1 : ℚ) = lam a * (seq (ρ k) j₀ : ℚ) := by
        intro k a
        have hu_k := congrFun (hφ₄_eq k) a
        dsimp [u_seq] at hu_k
        dsimp [lam]
        rw [← hu_k]
        have hca := hcJ_nz _ (eJ a).2
        have hcj := hcJ_nz j₀ hj₀_mem
        have hxj : (seq (τ (φ₄ k)) j₀ : ℚ) ≠ 0 := (hseq_unit (ρ k) j₀).1
        dsimp [ρ]
        have hden : (c j₀ : ℚ) * (seq (τ (φ₄ k)) j₀ : ℚ) ≠ 0 := mul_ne_zero hcj hxj
        field_simp [hca, hcj, hxj, hden]
      -- Can `J = Finset.univ`? NO! If `J = Finset.univ`, primitive `seq (ρ k)` has bounded height!
      have hJ_proper : J ≠ Finset.univ := by
        intro hJ_univ
        -- Clear denominators of `lam` to get a fixed bound on `H(seq (ρ k))`!
        let D : ℕ := ∏ a : Fin J.card, (lam a).den
        have hD_pos : 0 < D := Finset.prod_pos fun a _ => (lam a).pos
        -- For every k, `D * seq (ρ k) i` is divisible by `seq (ρ k) j₀`? Better:
        -- `(seq (ρ k) j₀).natAbs ∣ D`? Wait: `seq (ρ k)` is primitive, so `∑ a_i seq(ρ k) i = 1`
        -- Multiply by `D`: `seq (ρ k) j₀` divides `D`!
        have hj₀_bd : ∀ k : ℕ, |seq (ρ k) j₀| ≤ (D : ℤ) := by
          intro k
          obtain ⟨coef, hcoef⟩ := hseq_prim (ρ k)
          have hdvd : (seq (ρ k) j₀ : ℤ) ∣ (D : ℤ) := by
            have hq : (D : ℚ) = (seq (ρ k) j₀ : ℚ) *
                ∑ i : Fin r, (coef i : ℚ) * ((D : ℚ) * lam (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩)) := by
              rw [Finset.mul_sum]
              have h1 : ∑ i : Fin r, (seq (ρ k) j₀ : ℚ) *
                  ((coef i : ℚ) * ((D : ℚ) * lam (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩))) =
                  (D : ℚ) * ∑ i : Fin r, (coef i : ℚ) * (seq (ρ k) i : ℚ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hl := hlam_eq k (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩)
                rw [Equiv.apply_symm_apply] at hl
                rw [hl]; ring
              rw [h1]
              have hc1 : (∑ i : Fin r, (coef i : ℚ) * (seq (ρ k) i : ℚ)) = 1 := by exact_mod_cast hcoef
              rw [hc1, mul_one]
            -- Notice `(D : ℚ) * lam a` is an integer for every `a`!
            have hint : ∀ a : Fin J.card, ∃ m : ℤ, (m : ℚ) = (D : ℚ) * lam a := fun a => by
              refine ⟨(lam a).num * ((D / (lam a).den : ℕ) : ℤ), ?_⟩
              have hdvd_a : (lam a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
              have hmul : ((D / (lam a).den : ℕ) : ℚ) * ((lam a).den : ℚ) = (D : ℚ) := by
                exact_mod_cast Nat.div_mul_cancel hdvd_a
              have hden_ne : ((lam a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lam a).den_nz
              push_cast
              calc ((lam a).num : ℚ) * ((D / (lam a).den : ℕ) : ℚ)
                  = (((lam a).num : ℚ) / ((lam a).den : ℚ)) * (((D / (lam a).den : ℕ) : ℚ) * ((lam a).den : ℚ)) := by
                    field_simp [hden_ne]
                _ = lam a * (D : ℚ) := by rw [Rat.num_div_den, hmul]
                _ = (D : ℚ) * lam a := mul_comm _ _
            choose m_lam hm_lam using hint
            refine ⟨∑ i : Fin r, coef i * m_lam (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩), ?_⟩
            have hq2 : (D : ℚ) = (seq (ρ k) j₀ : ℚ) *
                ((∑ i : Fin r, coef i * m_lam (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩) : ℤ) : ℚ) := by
              rw [hq]; congr 1; push_cast
              exact Finset.sum_congr rfl fun i _ => by rw [hm_lam]
            exact_mod_cast hq2
          have habs_dvd : |seq (ρ k) j₀| ∣ (D : ℤ) := by
            rcases abs_cases (seq (ρ k) j₀) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; exact hdvd
            · rw [h]; exact neg_dvd.mpr hdvd
          exact Int.le_of_dvd (by positivity : (0 : ℤ) < (D : ℤ)) habs_dvd
        let M_lam : ℝ := (D : ℝ) * (⨆ a : Fin J.card, |(lam a : ℝ)|)
        obtain ⟨K₂, hK₂⟩ := hH_unbdd M_lam
        have hgt := hK₂ (ρ K₂) (hρ_mono.id_le K₂)
        have hle : (⨆ i : Fin r, |(seq (ρ K₂) i : ℝ)|) ≤ M_lam := by
          apply ciSup_le; intro i
          have hl := hlam_eq K₂ (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩)
          rw [Equiv.apply_symm_apply] at hl
          have hR : (seq (ρ K₂) i : ℝ) = (lam (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩) : ℝ) *
              (seq (ρ K₂) j₀ : ℝ) := by exact_mod_cast hl
          rw [hR, abs_mul]
          have h1 : |(lam (eJ.symm ⟨i, hJ_univ ▸ Finset.mem_univ i⟩) : ℝ)| ≤ ⨆ a : Fin J.card, |(lam a : ℝ)| :=
            le_ciSup_fin (fun a : Fin J.card => |(lam a : ℝ)|) _
          have h2 : |(seq (ρ K₂) j₀ : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hj₀_bd K₂
          calc |(lam _ : ℝ)| * |(seq (ρ K₂) j₀ : ℝ)|
              ≤ (⨆ a : Fin J.card, |(lam a : ℝ)|) * (D : ℝ) :=
                mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
            _ = M_lam := mul_comm _ _
        linarith
      -- Now `J ⊂neq Finset.univ`! Collapse `J` into `Lam * seq (ρ k) j₀` and contradict IH at `r' < r`!
      let Lam : ℚ := ∑ a : Fin J.card, lam a
      have hLam_ne : Lam ≠ 0 := by
        intro h0
        have hJsum : ∑ i ∈ J, (seq (ρ 0) i : ℚ) = 0 := by
          calc ∑ i ∈ J, (seq (ρ 0) i : ℚ)
              = ∑ a : Fin J.card, (seq (ρ 0) (eJ a).1 : ℚ) := by
                rw [← Finset.sum_coe_sort J (fun i => (seq (ρ 0) i : ℚ)),
                  ← Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (seq (ρ 0) i.1 : ℚ))]
            _ = ∑ a : Fin J.card, lam a * (seq (ρ 0) j₀ : ℚ) :=
                Finset.sum_congr rfl fun a _ => hlam_eq 0 a
            _ = Lam * (seq (ρ 0) j₀ : ℚ) := (Finset.sum_mul _ _ _).symm
            _ = 0 := by rw [h0, zero_mul]
        have hJsumZ : ∑ i ∈ J, seq (ρ 0) i = 0 := by exact_mod_cast hJsum
        exact hseq_nd (ρ 0) J hJ_nonempty hJsumZ
      -- Clear denominator `D_Lam := Lam.den` so every collapsed entry is an integer!
      let D_L : ℕ := Lam.den
      have hDL_pos : 0 < D_L := Lam.pos
      let N_L : ℤ := Lam.num
      have hNL_ne : N_L ≠ 0 := Rat.num_ne_zero.mpr hLam_ne
      have hLam_eq : (N_L : ℚ) = (D_L : ℚ) * Lam := by
        dsimp [N_L, D_L]
        have hden_ne : (Lam.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Lam.den_nz
        have h := Rat.num_div_den Lam
        field_simp [hden_ne] at h ⊢
        linarith
      obtain ⟨T_NL, hT_NL⟩ := exists_finset_places_of_ne_zero (N_L : ℚ) (by exact_mod_cast hNL_ne)
      obtain ⟨T_DL, hT_DL⟩ := exists_finset_places_of_ne_zero (D_L : ℚ) (Nat.cast_ne_zero.mpr hDL_pos.ne')
      let T' : Finset (FinitePlace ℚ) := T ∪ T_NL ∪ T_DL
      let Rest : Finset (Fin r) := Finset.univ \ J
      have hRest_ne : Rest.Nonempty := by
        have hc : Jᶜ.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
          exact hJ_proper h
        simpa [Rest, Finset.compl_eq_univ_sdiff] using hc
      let r' : ℕ := Rest.card + 1
      have hr'_ge1 : 1 ≤ r' := by omega
      have hr'_lt : r' < r := by
        have hcard : Rest.card + J.card = r := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
          simpa [Rest] using this
        omega
      let eRest : Fin Rest.card ≃ {i : Fin r // i ∈ Rest} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Rest)).symm
      -- Apply IH at `r' < r` with `T'` and `η`!
      obtain ⟨C', hC'_pos, hC'_bd⟩ := ih r' hr'_lt hr'_ge1 T' η hη
      -- Build the collapsed integer tuple `y_k : Fin r' → ℤ`:
      --   `y_k 0 = N_L * seq (ρ k) j₀`, `y_k (a + 1) = D_L * seq (ρ k) (eRest a)`
      let y_seq : ℕ → Fin r' → ℤ := fun k t =>
        if ht : t.1 = 0 then N_L * seq (ρ k) j₀
        else (D_L : ℤ) * seq (ρ k) (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1
      -- Compare `max |y_seq k|` with `H(seq (ρ k))`!
      let C_hi : ℝ := max (|(N_L : ℝ)|) (D_L : ℝ)
      have hChi_pos : 0 < C_hi := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      let M_lam_max : ℝ := max 1 (⨆ a : Fin J.card, |(lam a : ℝ)|)
      have hMlam_pos : 0 < M_lam_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let C_lo : ℝ := min (|(N_L : ℝ)| / M_lam_max) (D_L : ℝ)
      have hClo_pos : 0 < C_lo := by
        apply lt_min
        · exact div_pos (abs_pos.mpr (by exact_mod_cast hNL_ne)) hMlam_pos
        · positivity
      -- For every k, `y_seq k` has identical sum `(D_L) * ∑ seq (ρ k)`, no vanishing nonempty subsum,
      -- and `C_lo * H(seq (ρ k)) ≤ H(y_seq k) ≤ C_hi * H(seq (ρ k))`!
      -- Choose k large enough that `(D_L : ℝ) / ((ρ k : ℝ) + 1) < C' * C_lo * C_hi ^ (-η)` (or handle `1 - η` sign)!
      let C_rhs : ℝ := C' * min (C_lo ^ (1 - η)) (C_hi ^ (1 - η))
      have hCrhs_pos : 0 < C_rhs := mul_pos hC'_pos (lt_min (Real.rpow_pos_of_pos hClo_pos _)
        (Real.rpow_pos_of_pos hChi_pos _))
      obtain ⟨K₃, hK₃⟩ := exists_nat_gt ((D_L : ℝ) / C_rhs)
      let k := K₃
      -- Verify `y_seq k` satisfies all hypotheses (after dividing by gcd `d ≥ 1`!)
      have hy_ne : y_seq k ≠ 0 := by
        intro h0
        have h00 := congrFun h0 ⟨0, by omega⟩
        dsimp [y_seq] at h00
        have hxj : seq (ρ k) j₀ ≠ 0 := by exact_mod_cast (hseq_unit (ρ k) j₀).1
        exact mul_ne_zero hNL_ne hxj h00
      obtain ⟨d, w, hd_pos, hw_prim, hw_eq⟩ := exists_primitive_of_int_vec (y_seq k) hy_ne
      have hw_unit : ∀ t : Fin r', IsTUnit T' (w t : ℚ) := by
        intro t
        have hdvd : w t ∣ y_seq k t := ⟨(d : ℤ), by rw [mul_comm]; exact hw_eq t⟩
        apply isTUnit_of_dvd_int hdvd
        dsimp [y_seq]
        by_cases ht : t.1 = 0
        · rw [dif_pos ht, Int.cast_mul]
          exact isTUnit_mul (isTUnit_mono (Finset.subset_union_right.trans Finset.subset_union_left) hT_NL)
            (isTUnit_mono (Finset.subset_union_left.trans Finset.subset_union_left) (hseq_unit (ρ k) j₀))
        · rw [dif_neg ht, Int.cast_mul]
          exact isTUnit_mul (isTUnit_mono Finset.subset_union_right (by simpa using hT_DL))
            (isTUnit_mono (Finset.subset_union_left.trans Finset.subset_union_left) (hseq_unit (ρ k) _))
      have hw_nd : ∀ s : Finset (Fin r'), s.Nonempty → ∑ t ∈ s, w t ≠ 0 := by
        intro s hs_ne hsum0
        have hy_sum0 : ∑ t ∈ s, (y_seq k t : ℚ) = 0 := by
          have : ∑ t ∈ s, y_seq k t = (d : ℤ) * ∑ t ∈ s, w t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => hw_eq t
          rw [hsum0, mul_zero] at this
          exact_mod_cast this
        -- Lift `s` to a nonempty subset `K ⊆ Fin r` with `∑ i ∈ K, seq (ρ k) i = 0`!
        let t₀ : Fin r' := ⟨0, by omega⟩
        let sRest : Finset (Fin r) :=
          (s.erase t₀).image (fun t =>
            if h : t.1 = 0 then j₀ else (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1)
        let K : Finset (Fin r) := if t₀ ∈ s then J ∪ sRest else sRest
        have hsRest_sub : sRest ⊆ Rest := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
          have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
          rw [dif_neg ht0]; exact (eRest _).2
        have hdisj : Disjoint J sRest := Disjoint.mono_right hsRest_sub Finset.disjoint_sdiff
        have hK_ne : K.Nonempty := by
          dsimp [K]
          by_cases ht0 : t₀ ∈ s
          · rw [if_pos ht0]; exact hJ_nonempty.mono Finset.subset_union_left
          · rw [if_neg ht0]; obtain ⟨t, ht⟩ := hs_ne
            exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => ht0 (h ▸ ht), ht⟩)⟩
        have hsum_J : (D_L : ℚ) * ∑ i ∈ J, (seq (ρ k) i : ℚ) = (y_seq k t₀ : ℚ) := by
          have h1 : ∑ i ∈ J, (seq (ρ k) i : ℚ) = Lam * (seq (ρ k) j₀ : ℚ) := by
            calc ∑ i ∈ J, (seq (ρ k) i : ℚ)
                = ∑ a : Fin J.card, (seq (ρ k) (eJ a).1 : ℚ) := by
                  rw [← Finset.sum_coe_sort J (fun i => (seq (ρ k) i : ℚ)),
                    ← Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (seq (ρ k) i.1 : ℚ))]
              _ = ∑ a : Fin J.card, lam a * (seq (ρ k) j₀ : ℚ) :=
                  Finset.sum_congr rfl fun a _ => hlam_eq k a
              _ = Lam * (seq (ρ k) j₀ : ℚ) := (Finset.sum_mul _ _ _).symm
          rw [h1, ← mul_assoc, ← hLam_eq]
          dsimp [y_seq, t₀]; simp
        have hsum_sRest : (D_L : ℚ) * ∑ i ∈ sRest, (seq (ρ k) i : ℚ) =
            ∑ t ∈ s.erase t₀, (y_seq k t : ℚ) := by
          have hinj : Set.InjOn (fun t : Fin r' =>
              if h : t.1 = 0 then j₀ else (eRest ⟨t.1 - 1, by have := t.2; omega⟩).1) (s.erase t₀ : Set (Fin r')) := by
            intro a ha b hb hab
            have ha0 : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
            have hb0 : b.1 ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
            dsimp only at hab
            rw [dif_neg ha0, dif_neg hb0] at hab
            have hval := congrArg Fin.val (eRest.injective (Subtype.ext hab))
            dsimp at hval; exact Fin.ext (by omega)
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht0 : t.1 ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
          rw [dif_neg ht0]; dsimp [y_seq]; rw [dif_neg ht0]; push_cast; rfl
        have hK_sum : (D_L : ℚ) * ∑ i ∈ K, (seq (ρ k) i : ℚ) = 0 := by
          dsimp [K]
          by_cases ht0 : t₀ ∈ s
          · rw [if_pos ht0, Finset.sum_union hdisj, mul_add, hsum_J, hsum_sRest]
            rw [Finset.add_sum_erase s (fun t => (y_seq k t : ℚ)) ht0, hy_sum0]
          · rw [if_neg ht0, hsum_sRest, Finset.erase_eq_of_notMem ht0, hy_sum0]
        have hK_sum0 : ∑ i ∈ K, seq (ρ k) i = 0 := by
          have h1 : ∑ i ∈ K, (seq (ρ k) i : ℚ) = 0 :=
            (mul_eq_zero.mp hK_sum).resolve_left (Nat.cast_ne_zero.mpr hDL_pos.ne')
          exact_mod_cast h1
        exact hseq_nd (ρ k) K hK_ne hK_sum0
      -- Apply `hC'_bd` to `w` and scale up by `d ≥ 1`!
      haveI : NeZero r' := ⟨by omega⟩
      have hw_bd := hC'_bd w hw_prim hw_unit hw_nd
      -- Scale: `|(∑ y_seq k : ℝ)| = d * |(∑ w : ℝ)| ≥ C' * d^η * (⨆ |y_seq k|)^(1 - η) ≥ C' * (⨆ |y_seq k|)^(1 - η)`!
      let Hy : ℝ := ⨆ t : Fin r', |(y_seq k t : ℝ)|
      let Hw : ℝ := ⨆ t : Fin r', |(w t : ℝ)|
      let Hx : ℝ := ⨆ i : Fin r, |(seq (ρ k) i : ℝ)|
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hHy_eq : Hy = (d : ℝ) * Hw := by
        dsimp [Hy, Hw]
        rw [Real.mul_iSup_of_nonneg hd_posR.le]
        congr 1; funext t
        have : (y_seq k t : ℝ) = (d : ℝ) * (w t : ℝ) := by exact_mod_cast hw_eq t
        rw [this, abs_mul, abs_of_pos hd_posR]
      have hsum_y_eq : (∑ t : Fin r', (y_seq k t : ℝ)) = (D_L : ℝ) * ∑ i : Fin r, (seq (ρ k) i : ℝ) := by
        have hq : (∑ t : Fin r', (y_seq k t : ℚ)) = (D_L : ℚ) * ∑ i : Fin r, (seq (ρ k) i : ℚ) := by
          have hsplit : ∑ t : Fin r', (y_seq k t : ℚ) =
              (y_seq k 0 : ℚ) + ∑ a : Fin Rest.card, (y_seq k a.succ : ℚ) :=
            Fin.sum_univ_succ (f := fun t : Fin r' => (y_seq k t : ℚ))
          rw [hsplit]
          have h0 : (y_seq k 0 : ℚ) = (D_L : ℚ) * ∑ i ∈ J, (seq (ρ k) i : ℚ) := by
            have h1 : ∑ i ∈ J, (seq (ρ k) i : ℚ) = Lam * (seq (ρ k) j₀ : ℚ) := by
              calc ∑ i ∈ J, (seq (ρ k) i : ℚ)
                  = ∑ a : Fin J.card, (seq (ρ k) (eJ a).1 : ℚ) := by
                    rw [← Finset.sum_coe_sort J (fun i => (seq (ρ k) i : ℚ)),
                      ← Equiv.sum_comp eJ (fun i : {x // x ∈ J} => (seq (ρ k) i.1 : ℚ))]
                _ = ∑ a : Fin J.card, lam a * (seq (ρ k) j₀ : ℚ) :=
                    Finset.sum_congr rfl fun a _ => hlam_eq k a
                _ = Lam * (seq (ρ k) j₀ : ℚ) := (Finset.sum_mul _ _ _).symm
            rw [h1, ← mul_assoc, ← hLam_eq]; simp [y_seq]
          have hrest : ∑ a : Fin Rest.card, (y_seq k a.succ : ℚ) =
              (D_L : ℚ) * ∑ i ∈ Rest, (seq (ρ k) i : ℚ) := by
            rw [Finset.mul_sum, ← Finset.sum_coe_sort Rest (fun i => (D_L : ℚ) * (seq (ρ k) i : ℚ)),
              ← Equiv.sum_comp eRest (fun i : {x // x ∈ Rest} => (D_L : ℚ) * (seq (ρ k) i.1 : ℚ))]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [y_seq]
          rw [h0, hrest, ← mul_add]
          have hunion : J ∪ Rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ J)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hunion]
        exact_mod_cast hq
      have hsum_y_ge : C' * (Hy ^ (1 - η)) ≤ |(∑ t : Fin r', (y_seq k t : ℝ))| := by
        have hsum_dw : |(∑ t : Fin r', (y_seq k t : ℝ))| = (d : ℝ) * |(∑ t : Fin r', (w t : ℝ))| := by
          have : ∑ t : Fin r', (y_seq k t : ℝ) = (d : ℝ) * ∑ t : Fin r', (w t : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by exact_mod_cast hw_eq t
          rw [this, abs_mul, abs_of_pos hd_posR]
        rw [hsum_dw, hHy_eq]
        have hHw_pos : 0 < Hw := lt_of_lt_of_le zero_lt_one (primitive_sup_ge_one hw_prim)
        rw [Real.mul_rpow hd_posR.le hHw_pos.le]
        have hd_pow : (d : ℝ) ^ (1 - η) ≤ (d : ℝ) := by
          calc (d : ℝ) ^ (1 - η) ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
            _ = (d : ℝ) := Real.rpow_one _
        calc C' * ((d : ℝ) ^ (1 - η) * Hw ^ (1 - η))
            = (d : ℝ) ^ (1 - η) * (C' * Hw ^ (1 - η)) := by ring
          _ ≤ (d : ℝ) * (C' * Hw ^ (1 - η)) :=
              mul_le_mul_of_nonneg_right hd_pow (mul_nonneg hC'_pos.le (Real.rpow_nonneg hHw_pos.le _))
          _ ≤ (d : ℝ) * |(∑ t : Fin r', (w t : ℝ))| :=
              mul_le_mul_of_nonneg_left hw_bd hd_posR.le
      -- Compare `Hy` with `Hx`: `C_lo * Hx ≤ Hy ≤ C_hi * Hx`
      have hHy_le : Hy ≤ C_hi * Hx := by
        apply ciSup_le; intro t
        dsimp [y_seq]
        by_cases ht : t.1 = 0
        · rw [dif_pos ht, Int.cast_mul, abs_mul]
          exact mul_le_mul (le_max_left _ _) (le_ciSup_fin (fun j : Fin r => |(seq (ρ k) j : ℝ)|) j₀)
            (abs_nonneg _) hChi_pos.le
        · rw [dif_neg ht, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul (le_max_right _ _) (le_ciSup_fin (fun j : Fin r => |(seq (ρ k) j : ℝ)|) _)
            (abs_nonneg _) hChi_pos.le
      have hHy_ge : C_lo * Hx ≤ Hy := by
        have hHx_pos : 0 < Hx := lt_of_lt_of_le zero_lt_one (primitive_sup_ge_one (hseq_prim (ρ k)))
        rw [mul_comm, ← le_div_iff₀ hClo_pos]
        apply ciSup_le; intro i
        rw [le_div_iff₀ hClo_pos, mul_comm]
        by_cases hi : i ∈ J
        · have hl := hlam_eq k (eJ.symm ⟨i, hi⟩)
          rw [Equiv.apply_symm_apply] at hl
          have hR : |(seq (ρ k) i : ℝ)| = |(lam (eJ.symm ⟨i, hi⟩) : ℝ)| * |(seq (ρ k) j₀ : ℝ)| := by
            have h' : (seq (ρ k) i : ℝ) = (lam (eJ.symm ⟨i, hi⟩) : ℝ) * (seq (ρ k) j₀ : ℝ) := by
              exact_mod_cast hl
            rw [h', abs_mul]
          have hlam_le : |(lam (eJ.symm ⟨i, hi⟩) : ℝ)| ≤ M_lam_max :=
            le_trans (le_ciSup_fin (fun a : Fin J.card => |(lam a : ℝ)|) _) (le_max_right _ _)
          have hy0 : |(N_L : ℝ)| * |(seq (ρ k) j₀ : ℝ)| ≤ Hy := by
            have hle_t : |(y_seq k ⟨0, by omega⟩ : ℝ)| ≤ Hy :=
              le_ciSup_fin (fun t' : Fin r' => |(y_seq k t' : ℝ)|) ⟨0, by omega⟩
            have hy_val : (y_seq k ⟨0, by omega⟩ : ℝ) = (N_L : ℝ) * (seq (ρ k) j₀ : ℝ) := by
              dsimp [y_seq]; simp
            rw [hy_val, abs_mul] at hle_t; exact hle_t
          calc C_lo * |(seq (ρ k) i : ℝ)|
              ≤ (|(N_L : ℝ)| / M_lam_max) * (M_lam_max * |(seq (ρ k) j₀ : ℝ)|) := by
                rw [hR]
                exact mul_le_mul (min_le_left _ _)
                  (mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _))
                  (by positivity) (by positivity)
            _ = |(N_L : ℝ)| * |(seq (ρ k) j₀ : ℝ)| := by field_simp [hMlam_pos.ne']
            _ ≤ Hy := hy0
        · have hiR : i ∈ Rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          let a := eRest.symm ⟨i, hiR⟩
          let t : Fin r' := ⟨a.1 + 1, by have := a.2; omega⟩
          have hyt : (D_L : ℝ) * |(seq (ρ k) i : ℝ)| ≤ Hy := by
            have hle_t : |(y_seq k t : ℝ)| ≤ Hy :=
              le_ciSup_fin (fun t' : Fin r' => |(y_seq k t' : ℝ)|) t
            have hy_val : (y_seq k t : ℝ) = (D_L : ℝ) * (seq (ρ k) i : ℝ) := by
              have hyZ : y_seq k t = (D_L : ℤ) * seq (ρ k) i := by
                simp [y_seq, t, a]
              exact_mod_cast hyZ
            rw [hy_val, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hle_t
            exact hle_t
          calc C_lo * |(seq (ρ k) i : ℝ)| ≤ (D_L : ℝ) * |(seq (ρ k) i : ℝ)| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ ≤ Hy := hyt
      -- Combine lower bound on `Hy ^ (1 - η)` with upper bound `hseq_lt (ρ k)`!
      have hHx_pos : 0 < Hx := lt_of_lt_of_le zero_lt_one (primitive_sup_ge_one (hseq_prim (ρ k)))
      have hHy_pow_ge : min (C_lo ^ (1 - η)) (C_hi ^ (1 - η)) * Hx ^ (1 - η) ≤ Hy ^ (1 - η) := by
        rcases le_or_gt 0 (1 - η) with h1 | h1
        · calc min (C_lo ^ (1 - η)) (C_hi ^ (1 - η)) * Hx ^ (1 - η)
              ≤ C_lo ^ (1 - η) * Hx ^ (1 - η) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hHx_pos.le _)
            _ = (C_lo * Hx) ^ (1 - η) := (Real.mul_rpow hClo_pos.le hHx_pos.le).symm
            _ ≤ Hy ^ (1 - η) := Real.rpow_le_rpow (by positivity) hHy_ge h1
        · calc min (C_lo ^ (1 - η)) (C_hi ^ (1 - η)) * Hx ^ (1 - η)
              ≤ C_hi ^ (1 - η) * Hx ^ (1 - η) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hHx_pos.le _)
            _ = (C_hi * Hx) ^ (1 - η) := (Real.mul_rpow hChi_pos.le hHx_pos.le).symm
            _ ≤ Hy ^ (1 - η) :=
                Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hHy_ge) hHy_le h1.le
      have hlo_tot : C_rhs * Hx ^ (1 - η) ≤ (D_L : ℝ) * |(∑ i : Fin r, (seq (ρ k) i : ℝ))| := by
        have h1 : |(∑ t : Fin r', (y_seq k t : ℝ))| = (D_L : ℝ) * |(∑ i : Fin r, (seq (ρ k) i : ℝ))| := by
          rw [hsum_y_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (D_L : ℝ))]
        rw [← h1]
        calc C_rhs * Hx ^ (1 - η)
            = C' * (min (C_lo ^ (1 - η)) (C_hi ^ (1 - η)) * Hx ^ (1 - η)) := by dsimp [C_rhs]; ring
          _ ≤ C' * Hy ^ (1 - η) := mul_le_mul_of_nonneg_left hHy_pow_ge hC'_pos.le
          _ ≤ |(∑ t : Fin r', (y_seq k t : ℝ))| := hsum_y_ge
      have hhi_tot : (D_L : ℝ) * |(∑ i : Fin r, (seq (ρ k) i : ℝ))| <
          ((D_L : ℝ) / ((ρ k : ℝ) + 1)) * Hx ^ (1 - η) := by
        have hlt := hseq_lt (ρ k)
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (D_L : ℝ))
        simpa [div_eq_mul_inv, mul_assoc] using hmul
      have hcontra : C_rhs < (D_L : ℝ) / ((ρ k : ℝ) + 1) := by
        have hHx_pow_pos : 0 < Hx ^ (1 - η) := Real.rpow_pos_of_pos hHx_pos _
        have hlt := lt_of_le_of_lt hlo_tot hhi_tot
        exact lt_of_mul_lt_mul_right hlt hHx_pow_pos.le
      have hρ_gt : (D_L : ℝ) / C_rhs < (ρ k : ℝ) + 1 :=
        lt_of_lt_of_le hK₃ (by exact_mod_cast (Nat.le_trans (hρ_mono.id_le k) (Nat.le_succ _)))
      have hle_contra : (D_L : ℝ) / ((ρ k : ℝ) + 1) < C_rhs := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (ρ k : ℝ) + 1)]
        have := (div_lt_iff₀ hCrhs_pos).mp hρ_gt
        linarith
      linarith

/-- Theorem E (Evertse 1984 over `ℚ`): lower bound for arbitrary integer `T`-unit tuples with no
vanishing nonempty subsum. -/
theorem evertse_sunit_lower_bound (T : Finset (FinitePlace ℚ)) (r : ℕ) (hr : 1 ≤ r)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin r → ℤ,
      (∀ i : Fin r, IsTUnit T (x i : ℚ)) →
      (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, x i ≠ 0) →
      C * ((⨆ i : Fin r, |(x i : ℝ)|) ^ (1 - η)) ≤ |(∑ i : Fin r, (x i : ℝ))| := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨C, hC_pos, hC_bd⟩ := evertse_primitive r hr T η hη
  refine ⟨C, hC_pos, fun x hx_unit hx_nd => ?_⟩
  have hx_ne : x ≠ 0 := by
    intro h0; exact (hx_unit 0).1 (by simp [h0])
  obtain ⟨d, w, hd_pos, hw_prim, hw_eq⟩ := exists_primitive_of_int_vec x hx_ne
  have hw_unit : ∀ i : Fin r, IsTUnit T (w i : ℚ) := fun i =>
    isTUnit_of_dvd_int ⟨(d : ℤ), by rw [mul_comm]; exact hw_eq i⟩ (hx_unit i)
  have hw_nd : ∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, w i ≠ 0 := by
    intro s hs_ne h0
    apply hx_nd s hs_ne
    calc ∑ i ∈ s, x i = ∑ i ∈ s, (d : ℤ) * w i := Finset.sum_congr rfl fun i _ => hw_eq i
      _ = (d : ℤ) * ∑ i ∈ s, w i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [h0, mul_zero]
  have hw_bd := hC_bd w hw_prim hw_unit hw_nd
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hHw_pos : 0 < ⨆ i : Fin r, |(w i : ℝ)| :=
    lt_of_lt_of_le zero_lt_one (primitive_sup_ge_one hw_prim)
  have hHx_eq : (⨆ i : Fin r, |(x i : ℝ)|) = (d : ℝ) * ⨆ i : Fin r, |(w i : ℝ)| := by
    rw [Real.mul_iSup_of_nonneg hd_posR.le]
    congr 1; funext i
    have : (x i : ℝ) = (d : ℝ) * (w i : ℝ) := by exact_mod_cast hw_eq i
    rw [this, abs_mul, abs_of_pos hd_posR]
  have hsum_eq : |(∑ i : Fin r, (x i : ℝ))| = (d : ℝ) * |(∑ i : Fin r, (w i : ℝ))| := by
    have : ∑ i : Fin r, (x i : ℝ) = (d : ℝ) * ∑ i : Fin r, (w i : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by exact_mod_cast hw_eq i
    rw [this, abs_mul, abs_of_pos hd_posR]
  rw [hHx_eq, hsum_eq, Real.mul_rpow hd_posR.le hHw_pos.le]
  have hd_pow : (d : ℝ) ^ (1 - η) ≤ (d : ℝ) := by
    calc (d : ℝ) ^ (1 - η) ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
      _ = (d : ℝ) := Real.rpow_one _
  calc C * ((d : ℝ) ^ (1 - η) * (⨆ i : Fin r, |(w i : ℝ)|) ^ (1 - η))
      = (d : ℝ) ^ (1 - η) * (C * (⨆ i : Fin r, |(w i : ℝ)|) ^ (1 - η)) := by ring
    _ ≤ (d : ℝ) * (C * (⨆ i : Fin r, |(w i : ℝ)|) ^ (1 - η)) :=
        mul_le_mul_of_nonneg_right hd_pow (mul_nonneg hC_pos.le (Real.rpow_nonneg hHw_pos.le _))
    _ ≤ (d : ℝ) * |(∑ i : Fin r, (w i : ℝ))| := mul_le_mul_of_nonneg_left hw_bd hd_posR.le

end BecherBugeaud261209007
