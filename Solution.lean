module

public import Defs
public import FiniteStage
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace BecherBugeaud261209007

open Filter Topology
open scoped BigOperators

/-! ### 1. Cantor Tree, Uncountability, 2-adic Valuation & AP Survival Helpers -/

/-- Any set admitting an injection from `ℕ → Bool` is uncountable (Cantor diagonalization). -/
lemma uncountable_of_inj_nat_bool {α : Type*} {S : Set α} (f : (ℕ → Bool) → α)
    (hf_mem : ∀ ω, f ω ∈ S) (hf_inj : Function.Injective f) : ¬ S.Countable := by
  intro hcount
  have hrange : (Set.range f).Countable := hcount.mono (by rintro _ ⟨ω, rfl⟩; exact hf_mem ω)
  rw [Set.countable_iff_exists_surjective (Set.range_nonempty f)] at hrange
  obtain ⟨g, hg⟩ := hrange
  have hex : ∀ n : ℕ, ∃ ω : ℕ → Bool, f ω = (g n).1 := fun n => (g n).2
  choose h hh using hex
  let diag : ℕ → Bool := fun n => !(h n n)
  obtain ⟨n, hn⟩ := hg ⟨f diag, ⟨diag, rfl⟩⟩
  have heq : f (h n) = f diag := (hh n).trans (congrArg Subtype.val hn)
  have hbit := congrFun (hf_inj heq) n
  dsimp [diag] at hbit
  cases h n n <;> simp at hbit

/-- Limit point of a nested closed-interval Cantor tree indexed by `ω : ℕ → Bool`. -/
noncomputable def cantorLimit (L : (ℕ → Bool) → ℕ → ℝ) (ω : ℕ → Bool) : ℝ :=
  sSup (Set.range (fun n => L ω n))

lemma cantorLimit_mem_and_inj (L R : (ℕ → Bool) → ℕ → ℝ)
    (hL_mono : ∀ ω n, L ω n ≤ L ω (n + 1))
    (hR_anti : ∀ ω n, R ω (n + 1) ≤ R ω n)
    (hLR : ∀ ω n, L ω n < R ω n)
    (hsep : ∀ ω₁ ω₂ n, (∀ i < n, ω₁ i = ω₂ i) → ω₁ n = false → ω₂ n = true →
      R ω₁ (n + 1) < L ω₂ (n + 1)) :
    (∀ ω n, L ω n ≤ cantorLimit L ω ∧ cantorLimit L ω ≤ R ω n) ∧
      Function.Injective (cantorLimit L) := by
  classical
  have hL_le : ∀ ω {a b : ℕ}, a ≤ b → L ω a ≤ L ω b := by
    intro ω a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (hL_mono ω k)
  have hR_le : ∀ ω {a b : ℕ}, a ≤ b → R ω b ≤ R ω a := by
    intro ω a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans (hR_anti ω k) ih
  have hmem : ∀ ω n, L ω n ≤ cantorLimit L ω ∧ cantorLimit L ω ≤ R ω n := by
    intro ω n
    have hbdd : ∀ k : ℕ, L ω k ≤ R ω n := fun k =>
      le_trans (hL_le ω (le_max_left k n)) (le_trans (hLR ω (max k n)).le (hR_le ω (le_max_right k n)))
    have hbddAbove : BddAbove (Set.range (fun k => L ω k)) :=
      ⟨R ω n, by rintro _ ⟨k, rfl⟩; exact hbdd k⟩
    constructor
    · exact le_csSup hbddAbove ⟨n, rfl⟩
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hbdd k)
  refine ⟨hmem, fun ω₁ ω₂ heq => ?_⟩
  by_contra hne
  have hex : ∃ k : ℕ, ω₁ k ≠ ω₂ k := Function.ne_iff.mp hne
  let n := Nat.find hex
  have hn_ne : ω₁ n ≠ ω₂ n := Nat.find_spec hex
  have hpref : ∀ i < n, ω₁ i = ω₂ i := fun i hi => by
    by_contra h; exact Nat.find_min hex hi h
  cases h1 : ω₁ n <;> cases h2 : ω₂ n
  · exact hn_ne (h1.trans h2.symm)
  · have hlt := hsep ω₁ ω₂ n hpref h1 h2
    have hle1 := (hmem ω₁ (n + 1)).2
    have hle2 := (hmem ω₂ (n + 1)).1
    linarith
  · have hlt := hsep ω₂ ω₁ n (fun i hi => (hpref i hi).symm) h2 h1
    have hle1 := (hmem ω₂ (n + 1)).2
    have hle2 := (hmem ω₁ (n + 1)).1
    linarith
  · exact hn_ne (h1.trans h2.symm)

/-- 2-adic valuation on positive naturals (returns `0` on `0`). -/
def v2 (k : ℕ) : ℕ :=
  if h : k = 0 then 0
  else if k % 2 = 0 then 1 + v2 (k / 2) else 0
termination_by k

lemma v2_ap (i t : ℕ) : v2 (2 ^ i + t * 2 ^ (i + 1)) = i := by
  induction i with
  | zero =>
    unfold v2
    have hnz : 2 ^ 0 + t * 2 ^ 1 ≠ 0 := by omega
    have hodd : (2 ^ 0 + t * 2 ^ 1) % 2 ≠ 0 := by omega
    simp [hnz, hodd]
  | succ i ih =>
    unfold v2
    have hnz : 2 ^ (i + 1) + t * 2 ^ (i + 2) ≠ 0 := by positivity
    have hev : (2 ^ (i + 1) + t * 2 ^ (i + 2)) % 2 = 0 := by
      have : 2 ^ (i + 1) + t * 2 ^ (i + 2) = 2 * (2 ^ i + t * 2 ^ (i + 1)) := by ring
      omega
    have hdiv : (2 ^ (i + 1) + t * 2 ^ (i + 2)) / 2 = 2 ^ i + t * 2 ^ (i + 1) := by
      have : 2 ^ (i + 1) + t * 2 ^ (i + 2) = 2 * (2 ^ i + t * 2 ^ (i + 1)) := by ring
      omega
    rw [dif_neg hnz, if_pos hev, hdiv, ih]
    omega

/-- Congruence of `treePmf` when two schedules agree on `(K₀, K₀ + s]`. -/
lemma treePmf_congr {B : ℕ} {b₁ b₂ : ℕ → ℕ} {K₀ : ℕ} {x₀ : ℝ} :
    ∀ s : ℕ, (∀ k, K₀ < k → k ≤ K₀ + s → b₁ k = b₂ k) →
    ∀ m : ℕ, treePmf B b₁ K₀ x₀ s m = treePmf B b₂ K₀ x₀ s m := by
  intro s
  induction s with
  | zero => intro _ m; rfl
  | succ s ih =>
    intro hb m
    unfold treePmf
    dsimp only
    have h1 := ih (fun k hk1 hk2 => hb k hk1 (by omega)) (m / B)
    have h2 := hb (K₀ + s + 1) (by omega) (by omega)
    rw [h1, h2]

/-- Survival along an arithmetic progression of levels implies `entropy s ξ < 1`. -/
lemma entropy_lt_one_of_ap_survival {B s step k₀ : ℕ} (hB : 2 ≤ B) (hs : 2 ≤ s)
    (hstep : 1 ≤ step) (hk₀ : 1 ≤ k₀) (ξ : ℝ)
    (hsurv : ∀ t : ℕ,
      3 * (Qscale B s (k₀ + t * step) : ℝ) / (2 * (B : ℝ) ^ (k₀ + t * step)) ≤
        distT ((Qscale B s (k₀ + t * step) : ℝ) * ξ)) :
    entropy s ξ < 1 := by
  let q : ℕ → ℕ := fun t => Nat.log s (B ^ (k₀ + t * step - 1))
  let D₀ : ℕ := step * B + 1
  have hq_step : ∀ t : ℕ, q (t + 1) ≤ q t + D₀ := by
    intro t
    have h1 : s ^ q (t + 1) ≤ B ^ (k₀ + (t + 1) * step - 1) :=
      Nat.pow_log_le_self s (by positivity)
    have h2 : B ^ (k₀ + (t + 1) * step - 1) = B ^ (k₀ + t * step - 1) * B ^ step := by
      rw [← pow_add]; congr 1
      have : (t + 1) * step = t * step + step := by ring
      omega
    have h3 : B ^ (k₀ + t * step - 1) < s ^ (q t + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < s) (B ^ (k₀ + t * step - 1))
    have h4 : B ^ step ≤ s ^ (step * B) := by
      have hB_lt : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
      have h2s : 2 ^ B ≤ s ^ B := Nat.pow_le_pow_left hs B
      calc B ^ step ≤ (s ^ B) ^ step := Nat.pow_le_pow_left (le_trans hB_lt h2s) step
        _ = s ^ (B * step) := (pow_mul s B step).symm
        _ = s ^ (step * B) := by rw [Nat.mul_comm]
    have hlt : s ^ q (t + 1) < s ^ (q t + D₀) := by
      calc s ^ q (t + 1) ≤ B ^ (k₀ + t * step - 1) * B ^ step := by rw [← h2]; exact h1
        _ < s ^ (q t + 1) * B ^ step := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        _ ≤ s ^ (q t + 1) * s ^ (step * B) := Nat.mul_le_mul_left _ h4
        _ = s ^ (q t + D₀) := by rw [← pow_add]; congr 1; dsimp [D₀]; omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < s)).mp hlt)
  have hq_unbdd : ∀ n : ℕ, ∃ t : ℕ, n ≤ q t := by
    intro n
    refine ⟨(n + 1) * s, ?_⟩
    have h1 : s ^ (n + 1) ≤ 2 ^ ((n + 1) * s) := by
      calc s ^ (n + 1) ≤ (2 ^ s) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (s * (n + 1)) := (pow_mul 2 s _).symm
        _ = 2 ^ ((n + 1) * s) := by rw [Nat.mul_comm]
    have h2 : 2 ^ ((n + 1) * s) ≤ B ^ (k₀ + ((n + 1) * s) * step - 1) := by
      have hexp : (n + 1) * s ≤ k₀ + ((n + 1) * s) * step - 1 := by
        have : (n + 1) * s ≤ ((n + 1) * s) * step := Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact le_trans (Nat.pow_le_pow_left hB _) (Nat.pow_le_pow_right (by omega) hexp)
    have h3 : B ^ (k₀ + ((n + 1) * s) * step - 1) < s ^ (q ((n + 1) * s) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < s) _
    have hlt : s ^ (n + 1) < s ^ (q ((n + 1) * s) + 1) := lt_of_le_of_lt (le_trans h1 h2) h3
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < s)).mp hlt
    omega
  -- Uniform lower bound on `distT (s^n * ξ)` for all `n ≥ q 0`
  let δ : ℝ := 3 / (2 * (s : ℝ) ^ (D₀ + 1) * (B : ℝ))
  have hδ_pos : 0 < δ := by positivity
  apply entropy_lt_one_of_orbit_gap s hs ξ δ hδ_pos (q 0)
  intro n hn
  classical
  let t₀ := Nat.find (hq_unbdd n)
  have ht₀_ge : n ≤ q t₀ := Nat.find_spec (hq_unbdd n)
  have ht₀_le : q t₀ ≤ n + D₀ := by
    cases ht : t₀ with
    | zero => rw [ht] at ht₀_ge; omega
    | succ t' =>
      have hprev : ¬ n ≤ q t' := Nat.find_min (hq_unbdd n) (by omega)
      have := hq_step t'; omega
  have hbase_gap : 3 / (2 * (s : ℝ) * (B : ℝ)) ≤ distT ((s : ℝ) ^ (q t₀) * ξ) := by
    have hsurv_t := hsurv t₀
    have hQ_eq : (Qscale B s (k₀ + t₀ * step) : ℝ) = (s : ℝ) ^ (q t₀) := by simp [Qscale, q]
    rw [hQ_eq] at hsurv_t
    have hlt_B : (B : ℝ) ^ (k₀ + t₀ * step) < (s : ℝ) * (B : ℝ) * (s : ℝ) ^ (q t₀) := by
      have h1 := lt_mul_Qscale (by omega : 1 ≤ B) hs (k₀ + t₀ * step)
      have h2 : B ^ (k₀ + t₀ * step) = B * B ^ (k₀ + t₀ * step - 1) := by
        conv_lhs => rw [show k₀ + t₀ * step = (k₀ + t₀ * step - 1) + 1 by omega, pow_succ']
      have h3 : B ^ (k₀ + t₀ * step) < B * (s * Qscale B s (k₀ + t₀ * step)) := by
        rw [h2]; exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have h3R : (B : ℝ) ^ (k₀ + t₀ * step) < (B : ℝ) * ((s : ℝ) * (s : ℝ) ^ (q t₀)) := by
        simpa [Qscale, q] using (by exact_mod_cast h3 :
          (B : ℝ) ^ (k₀ + t₀ * step) < (B : ℝ) * ((s : ℝ) * (Qscale B s (k₀ + t₀ * step) : ℝ)))
      linarith
    have hfrac : 3 / (2 * (s : ℝ) * (B : ℝ)) ≤ 3 * (s : ℝ) ^ (q t₀) / (2 * (B : ℝ) ^ (k₀ + t₀ * step)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_trans hfrac hsurv_t
  have hmul_gap : distT ((s : ℝ) ^ (q t₀) * ξ) ≤ (s : ℝ) ^ D₀ * distT ((s : ℝ) ^ n * ξ) := by
    have heq : (s : ℝ) ^ (q t₀) * ξ = ((s ^ (q t₀ - n) : ℕ) : ℝ) * ((s : ℝ) ^ n * ξ) := by
      rw [Nat.cast_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ht₀_ge]
    rw [heq]
    have h1 := distT_nsmul_le (s ^ (q t₀ - n)) ((s : ℝ) ^ n * ξ)
    have h2 : ((s ^ (q t₀ - n) : ℕ) : ℝ) ≤ (s : ℝ) ^ D₀ := by
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ s)) (by omega)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (distT_nonneg _))
  have hcomb : 3 / (2 * (s : ℝ) * (B : ℝ)) ≤ (s : ℝ) ^ D₀ * distT ((s : ℝ) ^ n * ξ) :=
    le_trans hbase_gap hmul_gap
  dsimp [δ]
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ) * (B : ℝ))).mp hcomb
  rw [pow_succ]
  linarith

/-- Helper: for `B ≥ 4` and `r ≥ 2`, `1 / r < log_r B`. -/
lemma inv_lt_logb_of_ge_four {B r : ℕ} (hB : 4 ≤ B) (hr : 2 ≤ r) :
    1 / (r : ℝ) < Real.logb (r : ℝ) (B : ℝ) := by
  have hlogB : 1 < Real.log (B : ℝ) := by
    have h1 : Real.exp 1 < (B : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by
      have : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith)
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hlogr_lt : Real.log (r : ℝ) < (r : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ))]
  rw [Real.logb, div_lt_div_iff₀ (by positivity) hlogr_pos, one_mul]
  nlinarith

/-! ### 2. Case 1: `S = ∅` (all bases `≥ 2` normal, via unpruned base-4 Cantor tree) -/

lemma problem2_case_S_empty {R : Set ℕ} (hR : ∀ r ∈ R, 2 ≤ r) :
    ¬ ({ξ : ℝ | ∀ r ∈ R, IsNormalToBase r ξ}).Countable := by
  classical
  -- Phase `p ≥ 1`: bases `Icc 2 (p + 1)`, `T_p = p`, `ε_p = (1/2)^p`
  have hstage : ∀ p : ℕ, 1 ≤ p →
      ∃ Δ_min : ℕ, 1 ≤ Δ_min ∧
        ∀ (K₀ ΔK : ℕ) (a₀ : ℤ), Δ_min ≤ ΔK →
          ∃ m₀ m₁ : ℕ, m₀ < 4 ^ ΔK ∧ m₁ < 4 ^ ΔK ∧
            m₀ / 4 ^ (ΔK - 1) + 2 ≤ m₁ / 4 ^ (ΔK - 1) ∧
            ∀ m ∈ ({m₀, m₁} : Finset ℕ),
              ∀ x ∈ Set.Icc ((a₀ : ℝ) / (4 : ℝ) ^ K₀ + (m : ℝ) / (4 : ℝ) ^ (K₀ + ΔK))
                            ((a₀ : ℝ) / (4 : ℝ) ^ K₀ + ((m : ℝ) + 1) / (4 : ℝ) ^ (K₀ + ΔK)),
                ∀ r ∈ Finset.Icc 2 (p + 1), ∀ t ∈ Finset.Icc 1 p,
                  ‖(∑ n ∈ Finset.Ico ⌈(K₀ : ℝ) * Real.logb (r : ℝ) 4⌉₊
                      ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊,
                    e ((t : ℝ) * (r : ℝ) ^ n * x)) /
                    (((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊ -
                      ⌈(K₀ : ℝ) * Real.logb (r : ℝ) 4⌉₊ : ℕ) : ℝ) : ℂ)‖ < (1 / 2 : ℝ) ^ p := by
    intro p hp
    have hRne : (Finset.Icc 2 (p + 1)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hRge : ∀ r ∈ Finset.Icc 2 (p + 1), 2 ≤ r := fun r hr => (Finset.mem_Icc.mp hr).1
    have hε0 : (0 : ℝ) < (1 / 2 : ℝ) ^ p := by positivity
    have hε1 : (1 / 2 : ℝ) ^ p < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact finite_stage_unpruned hRne hRge hp hε0 hε1
  let Δ_phase : ℕ → ℕ := fun p =>
    if hp : 1 ≤ p then max (Classical.choose (hstage p hp)) (2 * (p + 2)) else 2
  have hΔ_ge1 : ∀ p, 1 ≤ Δ_phase p := by
    intro p; dsimp [Δ_phase]; split_ifs with hp
    · exact le_trans (Classical.choose_spec (hstage p hp)).1 (le_max_left _ _)
    · omega
  -- Phase `p ≥ 1` runs `N_phase p` steps of size `Δ_phase p`
  let N_phase : ℕ → ℕ := fun p => 2 ^ (p + 4) * (Δ_phase (p + 1) + 1) * (p + 3) + 1
  let phaseStart : ℕ → ℕ := fun p => Nat.rec 0 (fun k acc => acc + N_phase (k + 1)) p
  have hps_succ : ∀ p, phaseStart (p + 1) = phaseStart p + N_phase (p + 1) := fun _ => rfl
  have hps_mono : StrictMono phaseStart := strictMono_nat_of_lt_succ fun p => by
    rw [hps_succ]; dsimp [N_phase]; omega
  -- For any step `m`, its phase `phaseOf m` is the unique `p ≥ 1` with `phaseStart (p - 1) ≤ m < phaseStart p`
  have hex_phase : ∀ m : ℕ, ∃ p : ℕ, m < phaseStart p := fun m => ⟨m + 1, by
    have hle : m + 1 ≤ phaseStart (m + 1) := hps_mono.id_le (m + 1); omega⟩
  let phaseOf : ℕ → ℕ := fun m =>
    @Nat.find (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
  have hph_ge1 : ∀ m, 1 ≤ phaseOf m := by
    intro m
    have hlt : m < phaseStart (phaseOf m) :=
      @Nat.find_spec (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
    by_contra h0; have h' : phaseOf m = 0 := by omega
    rw [h'] at hlt; simp [phaseStart] at hlt
  have hph_lt : ∀ m, m < phaseStart (phaseOf m) := fun m =>
    @Nat.find_spec (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
  have hph_ge : ∀ m, phaseStart (phaseOf m - 1) ≤ m := fun m =>
    le_of_not_gt fun hlt =>
      @Nat.find_min (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
        (phaseOf m - 1) (by have h1 : 1 ≤ phaseOf m := hph_ge1 m; dsimp only [phaseOf] at h1 ⊢; omega) hlt
  have hph_mono : ∀ {m₁ m₂}, m₁ ≤ m₂ → phaseOf m₁ ≤ phaseOf m₂ := by
    intro m₁ m₂ hle
    by_contra hgt; push Not at hgt
    have h1 : phaseOf m₂ ≤ phaseOf m₁ - 1 := by omega
    have h2 := hps_mono.monotone h1
    have := hph_lt m₂; have := hph_ge m₁; omega
  have hph_at_start : ∀ p, 1 ≤ p → ∀ m, phaseStart (p - 1) ≤ m → p ≤ phaseOf m := by
    intro p hp m hm
    by_contra hlt; push Not at hlt
    have h1 : phaseOf m ≤ p - 1 := by omega
    have h2 := hps_mono.monotone h1
    have := hph_lt m; omega
  -- Depth sequence `stepK m`
  let stepΔ : ℕ → ℕ := fun m => Δ_phase (phaseOf m)
  let stepK : ℕ → ℕ := fun m => Nat.rec 1 (fun k acc => acc + stepΔ k) m
  have hK_succ : ∀ m, stepK (m + 1) = stepK m + stepΔ m := fun _ => rfl
  have hK_ge_m : ∀ m, m + 1 ≤ stepK m := by
    intro m; induction m with
    | zero => simp [stepK]
    | succ m ih => rw [hK_succ]; have := hΔ_ge1 (phaseOf m); dsimp [stepΔ]; omega
  -- Construct binary tree of integer numerator coordinates `nodeA ω m : ℤ`
  have hstep_child : ∀ m : ℕ, ∀ a₀ : ℤ,
      ∃ m₀ m₁ : ℕ, m₀ < 4 ^ (stepΔ m) ∧ m₁ < 4 ^ (stepΔ m) ∧
        m₀ / 4 ^ (stepΔ m - 1) + 2 ≤ m₁ / 4 ^ (stepΔ m - 1) ∧
        ∀ m' ∈ ({m₀, m₁} : Finset ℕ),
          ∀ x ∈ Set.Icc ((a₀ : ℝ) / (4 : ℝ) ^ (stepK m) + (m' : ℝ) / (4 : ℝ) ^ (stepK m + stepΔ m))
                        ((a₀ : ℝ) / (4 : ℝ) ^ (stepK m) + ((m' : ℝ) + 1) / (4 : ℝ) ^ (stepK m + stepΔ m)),
            ∀ r ∈ Finset.Icc 2 (phaseOf m + 1), ∀ t ∈ Finset.Icc 1 (phaseOf m),
              ‖(∑ n ∈ Finset.Ico ⌈(Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4⌉₊
                  ⌈((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊,
                e ((t : ℝ) * (r : ℝ) ^ n * x)) /
                (((⌈((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊ -
                  ⌈(Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4⌉₊ : ℕ) : ℝ) : ℂ)‖ < (1 / 2 : ℝ) ^ (phaseOf m) := by
    intro m a₀
    have hp := hph_ge1 m
    have hspec := (Classical.choose_spec (hstage (phaseOf m) hp)).2
    have hΔle : Classical.choose (hstage (phaseOf m) hp) ≤ stepΔ m := by
      dsimp [stepΔ, Δ_phase]; rw [dif_pos hp]; exact le_max_left _ _
    exact hspec (stepK m) (stepΔ m) a₀ hΔle
  let childM : ℕ → ℤ → Bool → ℕ := fun m a₀ bit =>
    if bit then Classical.choose (Classical.choose_spec (hstep_child m a₀))
    else Classical.choose (hstep_child m a₀)
  let nodeA : (ℕ → Bool) → ℕ → ℤ := fun ω m =>
    Nat.rec 0 (fun k a => a * (4 ^ (stepΔ k) : ℤ) + (childM k a (ω k) : ℤ)) m
  have hnodeA_succ : ∀ ω m, nodeA ω (m + 1) =
      nodeA ω m * (4 ^ (stepΔ m) : ℤ) + (childM m (nodeA ω m) (ω m) : ℤ) := fun _ _ => rfl
  let L : (ℕ → Bool) → ℕ → ℝ := fun ω m => (Int.cast (nodeA ω m) : ℝ) / (4 : ℝ) ^ (stepK m)
  let R : (ℕ → Bool) → ℕ → ℝ := fun ω m => ((Int.cast (nodeA ω m) : ℝ) + 1) / (4 : ℝ) ^ (stepK m)
  have hchild_spec : ∀ m a₀,
      childM m a₀ false < 4 ^ (stepΔ m) ∧ childM m a₀ true < 4 ^ (stepΔ m) ∧
      childM m a₀ false / 4 ^ (stepΔ m - 1) + 2 ≤ childM m a₀ true / 4 ^ (stepΔ m - 1) := by
    intro m a₀
    have hs := Classical.choose_spec (Classical.choose_spec (hstep_child m a₀))
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hL_eq_shift : ∀ ω m, L ω (m + 1) =
      L ω m + (childM m (nodeA ω m) (ω m) : ℝ) / (4 : ℝ) ^ (stepK m + stepΔ m) := by
    intro ω m
    dsimp [L]; rw [hnodeA_succ, hK_succ]; push_cast; rw [pow_add]
    field_simp [show (4 : ℝ) ^ (stepK m) ≠ 0 by positivity, show (4 : ℝ) ^ (stepΔ m) ≠ 0 by positivity]
  have hR_eq_shift : ∀ ω m, R ω (m + 1) =
      L ω m + ((childM m (nodeA ω m) (ω m) : ℝ) + 1) / (4 : ℝ) ^ (stepK m + stepΔ m) := by
    intro ω m
    dsimp [L, R]; rw [hnodeA_succ, hK_succ]; push_cast; rw [pow_add]
    field_simp [show (4 : ℝ) ^ (stepK m) ≠ 0 by positivity, show (4 : ℝ) ^ (stepΔ m) ≠ 0 by positivity]; ring
  have hnodeA_pref : ∀ ω₁ ω₂ m, (∀ i < m, ω₁ i = ω₂ i) → nodeA ω₁ m = nodeA ω₂ m := by
    intro ω₁ ω₂ m hpref
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hnodeA_succ, hnodeA_succ, ih (fun i hi => hpref i (by omega)), hpref m (by omega)]
  have hcantor := cantorLimit_mem_and_inj L R
    (fun ω m => by rw [hL_eq_shift]; linarith [show (0 : ℝ) ≤ (childM m (nodeA ω m) (ω m) : ℝ) / (4 : ℝ) ^ (stepK m + stepΔ m) by positivity])
    (fun ω m => by
      rw [hR_eq_shift]; dsimp [L, R]
      have hlt : childM m (nodeA ω m) (ω m) < 4 ^ (stepΔ m) := by
        cases ω m
        · exact (hchild_spec m (nodeA ω m)).1
        · exact (hchild_spec m (nodeA ω m)).2.1
      have hle : (childM m (nodeA ω m) (ω m) : ℝ) + 1 ≤ (4 : ℝ) ^ (stepΔ m) := by exact_mod_cast hlt
      have hdiv : ((childM m (nodeA ω m) (ω m) : ℝ) + 1) / (4 : ℝ) ^ (stepK m + stepΔ m) ≤
          1 / (4 : ℝ) ^ (stepK m) := by
        rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (4 : ℝ) ^ (stepK m) by positivity]
      have hadd : (nodeA ω m : ℝ) / (4 : ℝ) ^ (stepK m) + 1 / (4 : ℝ) ^ (stepK m) =
          ((nodeA ω m : ℝ) + 1) / (4 : ℝ) ^ (stepK m) := by ring
      linarith)
    (fun ω m => div_lt_div_of_pos_right (by linarith) (by positivity))
    (fun ω₁ ω₂ m hpref h1 h2 => by
      have ha_eq := hnodeA_pref ω₁ ω₂ m hpref
      rw [hR_eq_shift, hL_eq_shift, h1, h2]
      dsimp [L]; rw [ha_eq]
      have hsep := (hchild_spec m (nodeA ω₂ m)).2.2
      have hq_pos : 0 < 4 ^ (stepΔ m - 1) := by positivity
      have hlt_nat : childM m (nodeA ω₂ m) false + 1 < childM m (nodeA ω₂ m) true := by
        set q := 4 ^ (stepΔ m - 1)
        set c₀ := childM m (nodeA ω₂ m) false
        set c₁ := childM m (nodeA ω₂ m) true
        have hmul : q * (c₀ / q + 2) ≤ q * (c₁ / q) := Nat.mul_le_mul_left q hsep
        rw [Nat.mul_add] at hmul
        have h1' := Nat.div_add_mod c₀ q
        have h2' := Nat.mod_lt c₀ hq_pos
        have h3' := Nat.div_add_mod c₁ q
        omega
      have hlt_R : (childM m (nodeA ω₂ m) false : ℝ) + 1 < (childM m (nodeA ω₂ m) true : ℝ) := by
        exact_mod_cast hlt_nat
      have hdiv := div_lt_div_of_pos_right hlt_R (by positivity : (0 : ℝ) < (4 : ℝ) ^ (stepK m + stepΔ m))
      linarith)
  apply uncountable_of_inj_nat_bool (cantorLimit L) _ hcantor.2
  intro ω r hr
  have hr2 : 2 ≤ r := hR r hr
  apply isNormalToBase_of_weyl r hr2 (cantorLimit L ω)
  intro t ht
  let b_seq : ℕ → ℕ := fun m => ⌈(Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4⌉₊
  have hlog_pos : 0 < Real.logb (r : ℝ) 4 := Real.logb_pos (by exact_mod_cast (by omega : 1 < r)) (by norm_num)
  have hlog_gt : 1 / (r : ℝ) < Real.logb (r : ℝ) 4 := inv_lt_logb_of_ge_four le_rfl hr2
  have hlog_le : Real.logb (r : ℝ) 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h2 : Real.logb (r : ℝ) 4 ≤ Real.logb 2 4 := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) (by exact_mod_cast hr2))
    have hval : Real.logb 2 4 = 2 := by rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith
  simp_rw [← mul_assoc]
  apply tendsto_weyl_of_blocks (fun n => e ((t : ℝ) * (r : ℝ) ^ n * cantorLimit L ω))
    (fun n => by rw [norm_e]) b_seq
  · rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((M : ℝ) / Real.logb (r : ℝ) 4)
    refine ⟨m₀, fun m hm => ?_⟩
    have h1 : (M : ℝ) / Real.logb (r : ℝ) 4 < (Nat.cast (stepK m) : ℝ) :=
      lt_of_lt_of_le hm₀ (by exact_mod_cast le_trans hm (by have := hK_ge_m m; omega))
    have h2 : (M : ℝ) < (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 := (div_lt_iff₀ hlog_pos).mp h1
    have h3 : (M : ℝ) < (b_seq m : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil _)
    exact_mod_cast h3.le
  · intro ε hε
    have ht0 : Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨p_eps, hp_eps⟩ := (ht0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    let p₀ := max (max r (max t 2)) p_eps
    have hp₀_ge2 : 2 ≤ p₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    refine ⟨phaseStart (p₀ - 1), fun m hm => ?_⟩
    have hp_ge : p₀ ≤ phaseOf m := hph_at_start p₀ (by omega) m hm
    set p := phaseOf m
    have hp2 : 2 ≤ p := le_trans hp₀_ge2 hp_ge
    have hr_mem : r ∈ Finset.Icc 2 (p + 1) := Finset.mem_Icc.mpr ⟨hr2, by
      have : r ≤ p₀ := le_trans (le_max_left _ _) (le_max_left _ _); omega⟩
    have ht_mem : t ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨ht, by
      have : t ≤ p₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _); omega⟩
    have hbm_pos : 0 < b_seq m := by
      have hpos : (0 : ℝ) < (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 :=
        mul_pos (by exact_mod_cast (by have := hK_ge_m m; omega : 0 < stepK m)) hlog_pos
      exact Nat.ceil_pos.mpr hpos
    have hΔ_ge_2p : 2 * (p + 2) ≤ stepΔ m := by
      dsimp [stepΔ, Δ_phase]; rw [dif_pos (by omega)]; exact le_max_right _ _
    have hbm_lt : b_seq m < b_seq (m + 1) := by
      have hΔlog : 2 < (stepΔ m : ℝ) * Real.logb (r : ℝ) 4 := by
        have h1 : (2 * (p + 2) : ℝ) ≤ (stepΔ m : ℝ) := by exact_mod_cast hΔ_ge_2p
        have h2 : (r : ℝ) ≤ (p + 1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr_mem).2
        have h3 : 1 / ((p + 1 : ℕ) : ℝ) < Real.logb (r : ℝ) 4 :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) hlog_gt
        have h4 : 2 < (2 * (p + 2 : ℝ)) * (1 / ((p + 1 : ℕ) : ℝ)) := by
          rw [mul_one_div, lt_div_iff₀ (by positivity)]; push_cast; linarith
        calc 2 < (2 * (p + 2 : ℝ)) * (1 / ((p + 1 : ℕ) : ℝ)) := h4
          _ ≤ (stepΔ m : ℝ) * Real.logb (r : ℝ) 4 :=
              mul_le_mul h1 h3.le (by positivity) (by positivity)
      have hB_ge : ((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) 4 ≤ (b_seq (m + 1) : ℝ) := by
        dsimp [b_seq]; rw [hK_succ]; exact Nat.le_ceil _
      have hA_lt : (b_seq m : ℝ) < (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
      have hltR : (b_seq m : ℝ) < (b_seq (m + 1) : ℝ) := by push_cast at hB_ge; linarith
      exact_mod_cast hltR
    have hweyl_bd : ‖(∑ n ∈ Finset.Ico (b_seq m) (b_seq (m + 1)),
        e ((t : ℝ) * (r : ℝ) ^ n * cantorLimit L ω)) / ((b_seq (m + 1) - b_seq m : ℕ) : ℂ)‖ ≤ ε := by
      have hcs := (Classical.choose_spec (Classical.choose_spec (hstep_child m (nodeA ω m)))).2.2.2
      have hcm_mem : childM m (nodeA ω m) (ω m) ∈
          ({Classical.choose (hstep_child m (nodeA ω m)),
            Classical.choose (Classical.choose_spec (hstep_child m (nodeA ω m)))} : Finset ℕ) := by
        cases ω m <;> simp [childM]
      have hx_mem : cantorLimit L ω ∈ Set.Icc
          ((Int.cast (nodeA ω m) : ℝ) / (4 : ℝ) ^ (stepK m) + (childM m (nodeA ω m) (ω m) : ℝ) / (4 : ℝ) ^ (stepK m + stepΔ m))
          ((Int.cast (nodeA ω m) : ℝ) / (4 : ℝ) ^ (stepK m) + ((childM m (nodeA ω m) (ω m) : ℝ) + 1) / (4 : ℝ) ^ (stepK m + stepΔ m)) := by
        have hm1 := hcantor.1 ω (m + 1)
        rw [hL_eq_shift, hR_eq_shift] at hm1
        exact hm1
      have hlt := hcs _ hcm_mem (cantorLimit L ω) hx_mem r hr_mem t ht_mem
      have hε_le : (1 / 2 : ℝ) ^ p ≤ ε := (hp_eps p (le_trans (le_max_right _ _) hp_ge)).le
      have hcast : (((b_seq (m + 1) - b_seq m : ℕ) : ℝ) : ℂ) = ((b_seq (m + 1) - b_seq m : ℕ) : ℂ) :=
        Complex.ofReal_natCast _
      have hrew : b_seq (m + 1) = ⌈((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) 4⌉₊ := rfl
      rw [hrew, ← hcast]
      exact le_trans hlt.le hε_le
    have hratio_bd : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) / (b_seq m : ℝ) ≤ ε := by
      -- Since `p ≥ 2`, `stepK m ≥ phaseStart (p - 1) ≥ N_phase (p - 1) ≥ 2^(p + 3) * (stepΔ m + 1) * (p + 2)`!
      have hK_big : 2 ^ (p + 3) * (stepΔ m + 1) * (p + 2) ≤ stepK m := by
        have h1 : phaseStart (p - 1) ≤ m := hph_ge m
        have h2 : N_phase (p - 1) ≤ phaseStart (p - 1) := by
          have : p - 1 = (p - 2) + 1 := by omega
          conv_rhs => rw [this, hps_succ]
          have : (p - 2) + 1 = p - 1 := by omega
          rw [this]; omega
        have h3 : 2 ^ (p + 3) * (stepΔ m + 1) * (p + 2) ≤ N_phase (p - 1) := by
          dsimp only [N_phase, stepΔ]
          change 2 ^ (p + 3) * (Δ_phase p + 1) * (p + 2) ≤ 2 ^ (p - 1 + 4) * (Δ_phase (p - 1 + 1) + 1) * (p - 1 + 3) + 1
          have heq1 : p - 1 + 4 = p + 3 := by omega
          have heq2 : p - 1 + 1 = p := by omega
          have heq3 : p - 1 + 3 = p + 2 := by omega
          rw [heq1, heq2, heq3]; omega
        have h4 := hK_ge_m m
        omega
      have hnum : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) ≤ 2 * ((stepΔ m : ℝ) + 1) := by
        have hB_lt : (b_seq (m + 1) : ℝ) < ((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) 4 + 1 := by
          dsimp [b_seq]; rw [hK_succ]; exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
        have hA_ge : (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 ≤ (b_seq m : ℝ) := Nat.le_ceil _
        rw [Nat.cast_sub hbm_lt.le]
        push_cast at hB_lt
        nlinarith
      have hden : (2 : ℝ) ^ (p + 3) * ((stepΔ m : ℝ) + 1) ≤ (b_seq m : ℝ) := by
        have hA_ge : (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 ≤ (b_seq m : ℝ) := Nat.le_ceil _
        have hK_R : (2 : ℝ) ^ (p + 3) * ((stepΔ m : ℝ) + 1) * ((p + 2 : ℕ) : ℝ) ≤ (Nat.cast (stepK m) : ℝ) := by
          exact_mod_cast hK_big
        have hr_le : (r : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by
          have := (Finset.mem_Icc.mp hr_mem).2; exact_mod_cast (by omega : r ≤ p + 2)
        have hinv : 1 / ((p + 2 : ℕ) : ℝ) ≤ Real.logb (r : ℝ) 4 :=
          le_trans (one_div_le_one_div_of_le (by positivity) hr_le) hlog_gt.le
        have hmul : (2 : ℝ) ^ (p + 3) * ((stepΔ m : ℝ) + 1) ≤ (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 := by
          calc (2 : ℝ) ^ (p + 3) * ((stepΔ m : ℝ) + 1)
              = ((2 : ℝ) ^ (p + 3) * ((stepΔ m : ℝ) + 1) * ((p + 2 : ℕ) : ℝ)) * (1 / ((p + 2 : ℕ) : ℝ)) := by
                field_simp [show ((p + 2 : ℕ) : ℝ) ≠ 0 by positivity]
            _ ≤ (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) 4 := mul_le_mul hK_R hinv (by positivity) (by positivity)
        linarith
      have hratio_le : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) / (b_seq m : ℝ) ≤ (1 / 2 : ℝ) ^ p := by
        rw [div_le_iff₀ (by exact_mod_cast hbm_pos)]
        have h1 : (1 / 2 : ℝ) ^ p * ((2 : ℝ) ^ (p + 3) * ((stepΔ m : ℝ) + 1)) = 8 * ((stepΔ m : ℝ) + 1) := by
          rw [one_div_pow, pow_add]; field_simp [show (2 : ℝ) ^ p ≠ 0 by positivity]; norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p by positivity]
      exact le_trans hratio_le (hp_eps p (le_trans (le_max_right _ _) hp_ge)).le
    exact ⟨hbm_pos, hbm_lt, hweyl_bd, hratio_bd⟩

/-! ### 3. Case 2: `R = ∅` (all bases `≥ 2` have entropy `< 1`, via level-by-level surviving Cantor tree) -/

lemma problem2_case_R_empty {S : Set ℕ} (hS : ∀ s ∈ S, 2 ≤ s) :
    ¬ ({ξ : ℝ | ∀ s ∈ S, entropy s ξ < 1}).Countable := by
  classical
  let B : ℕ := 2 ^ 24
  have hB100 : 100 ≤ B := by norm_num [B]
  have hB2 : 2 ≤ B := by norm_num [B]
  let b : ℕ → ℕ := fun k => v2 k + 2
  have hb2 : ∀ k, 2 ≤ b k := fun k => by dsimp [b]; omega
  -- At every level `k ≥ 1` and parent coordinate `a : ℤ`, there exist two surviving digits `d₀ + 2 ≤ d₁ < B`!
  have htwo_digits : ∀ (k : ℕ) (a : ℤ),
      ∃ d₀ d₁ : ℕ, d₀ < B ∧ d₁ < B ∧ d₀ + 2 ≤ d₁ ∧
        0 < transW B (lamScale B (b (k + 1)) (k + 1))
          ((Qscale B (b (k + 1)) (k + 1) : ℝ) * ((a : ℝ) / (B : ℝ) ^ k)) d₀ ∧
        0 < transW B (lamScale B (b (k + 1)) (k + 1))
          ((Qscale B (b (k + 1)) (k + 1) : ℝ) * ((a : ℝ) / (B : ℝ) ^ k)) d₁ := by
    intro k a
    set lam := lamScale B (b (k + 1)) (k + 1)
    set u := (Qscale B (b (k + 1)) (k + 1) : ℝ) * ((a : ℝ) / (B : ℝ) ^ k)
    have hlam := lamScale_bounds (by omega : 1 ≤ B) (hb2 (k + 1)) (k + 1)
    have hlam0 : 0 < lam := lt_trans (by positivity) hlam.1
    let PosD := (Finset.range B).filter (fun d => 0 < transW B lam u d)
    have hPos_sum : ∑ d ∈ PosD, transW B lam u d = 1 := by
      rw [← transW_sum_one hB100 hlam0 hlam.2 u]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hle : ¬ 0 < transW B lam u d := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
      exact le_antisymm (not_lt.mp hle) (transW_nonneg hB100 hlam0 hlam.2 u d)
    have hPos_ne : PosD.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hPos_sum; norm_num at hPos_sum
    obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := Finset.exists_min_image PosD id hPos_ne
    have hex_d₁ : ∃ d₁ ∈ PosD, d₀ + 2 ≤ d₁ := by
      by_contra hnone; push Not at hnone
      have hsub : PosD ⊆ {d₀, d₀ + 1} := by
        intro d hd
        have hge : d₀ ≤ d := hd₀_min d hd
        have hlt := hnone d hd
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hcard : PosD.card ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
      have hle : ∑ d ∈ PosD, transW B lam u d ≤ 2 / ((B : ℝ) - 12) := by
        calc ∑ d ∈ PosD, transW B lam u d
            ≤ ∑ _d ∈ PosD, (1 / ((B : ℝ) - 12)) := Finset.sum_le_sum fun d _ => transW_le hB100 hlam0 hlam.2 u d
          _ = (PosD.card : ℝ) * (1 / ((B : ℝ) - 12)) := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / ((B : ℝ) - 12)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num [B])
          _ = 2 / ((B : ℝ) - 12) := by ring
      have hlt1 : 2 / ((B : ℝ) - 12) < 1 := by norm_num [B]
      exact absurd (hPos_sum ▸ hle) (not_le_of_gt hlt1)
    obtain ⟨d₁, hd₁_mem, hd₁_sep⟩ := hex_d₁
    exact ⟨d₀, d₁, Finset.mem_range.mp (Finset.mem_filter.mp hd₀_mem).1,
      Finset.mem_range.mp (Finset.mem_filter.mp hd₁_mem).1, hd₁_sep,
      (Finset.mem_filter.mp hd₀_mem).2, (Finset.mem_filter.mp hd₁_mem).2⟩
  let childD : ℕ → ℤ → Bool → ℕ := fun k a bit =>
    if bit then Classical.choose (Classical.choose_spec (htwo_digits k a))
    else Classical.choose (htwo_digits k a)
  let nodeA : (ℕ → Bool) → ℕ → ℤ := fun ω k =>
    Nat.rec 0 (fun j a => a * (B : ℤ) + (childD j a (ω j) : ℤ)) k
  have hnodeA_succ : ∀ ω k, nodeA ω (k + 1) = nodeA ω k * (B : ℤ) + (childD k (nodeA ω k) (ω k) : ℤ) :=
    fun _ _ => rfl
  let L : (ℕ → Bool) → ℕ → ℝ := fun ω k => (Int.cast (nodeA ω k) : ℝ) / (B : ℝ) ^ k
  let R : (ℕ → Bool) → ℕ → ℝ := fun ω k => ((Int.cast (nodeA ω k) : ℝ) + 1) / (B : ℝ) ^ k
  have hchild_spec : ∀ k a,
      childD k a false < B ∧ childD k a true < B ∧ childD k a false + 2 ≤ childD k a true ∧
      0 < transW B (lamScale B (b (k + 1)) (k + 1))
        ((Qscale B (b (k + 1)) (k + 1) : ℝ) * ((a : ℝ) / (B : ℝ) ^ k)) (childD k a false) ∧
      0 < transW B (lamScale B (b (k + 1)) (k + 1))
        ((Qscale B (b (k + 1)) (k + 1) : ℝ) * ((a : ℝ) / (B : ℝ) ^ k)) (childD k a true) := by
    intro k a
    exact Classical.choose_spec (Classical.choose_spec (htwo_digits k a))
  have hL_shift : ∀ ω k, L ω (k + 1) = L ω k + (childD k (nodeA ω k) (ω k) : ℝ) / (B : ℝ) ^ (k + 1) := by
    intro ω k; dsimp [L]; rw [hnodeA_succ]; push_cast; rw [pow_succ]
    field_simp [show (B : ℝ) ^ k ≠ 0 by positivity, show (B : ℝ) ≠ 0 by positivity]
  have hR_shift : ∀ ω k, R ω (k + 1) = L ω k + ((childD k (nodeA ω k) (ω k) : ℝ) + 1) / (B : ℝ) ^ (k + 1) := by
    intro ω k; dsimp [L, R]; rw [hnodeA_succ]; push_cast; rw [pow_succ]
    field_simp [show (B : ℝ) ^ k ≠ 0 by positivity, show (B : ℝ) ≠ 0 by positivity]; ring
  have hnodeA_pref : ∀ ω₁ ω₂ k, (∀ i < k, ω₁ i = ω₂ i) → nodeA ω₁ k = nodeA ω₂ k := by
    intro ω₁ ω₂ k hpref; induction k with
    | zero => rfl
    | succ k ih => rw [hnodeA_succ, hnodeA_succ, ih (fun i hi => hpref i (by omega)), hpref k (by omega)]
  have hcantor := cantorLimit_mem_and_inj L R
    (fun ω k => by rw [hL_shift]; linarith [show (0 : ℝ) ≤ (childD k (nodeA ω k) (ω k) : ℝ) / (B : ℝ) ^ (k + 1) by positivity])
    (fun ω k => by
      rw [hR_shift]; dsimp [L, R]
      have hlt : childD k (nodeA ω k) (ω k) < B := by
        cases ω k <;> [exact (hchild_spec k (nodeA ω k)).1; exact (hchild_spec k (nodeA ω k)).2.1]
      have hle : (childD k (nodeA ω k) (ω k) : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast hlt
      have hdiv : ((childD k (nodeA ω k) (ω k) : ℝ) + 1) / (B : ℝ) ^ (k + 1) ≤ 1 / (B : ℝ) ^ k := by
        rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (B : ℝ) ^ k by positivity]
      have hadd : (nodeA ω k : ℝ) / (B : ℝ) ^ k + 1 / (B : ℝ) ^ k = ((nodeA ω k : ℝ) + 1) / (B : ℝ) ^ k := by ring
      linarith)
    (fun ω k => div_lt_div_of_pos_right (by linarith) (by positivity))
    (fun ω₁ ω₂ k hpref h1 h2 => by
      have ha_eq := hnodeA_pref ω₁ ω₂ k hpref
      rw [hR_shift, hL_shift, h1, h2]; dsimp [L]; rw [ha_eq]
      have hlt_R : (childD k (nodeA ω₂ k) false : ℝ) + 1 < (childD k (nodeA ω₂ k) true : ℝ) := by
        exact_mod_cast (show childD k (nodeA ω₂ k) false + 1 < childD k (nodeA ω₂ k) true by
          have := (hchild_spec k (nodeA ω₂ k)).2.2.1; omega)
      linarith [div_lt_div_of_pos_right hlt_R (by positivity : (0 : ℝ) < (B : ℝ) ^ (k + 1))])
  apply uncountable_of_inj_nat_bool (cantorLimit L) _ hcantor.2
  intro ω s hs
  have hs2 : 2 ≤ s := hS s hs
  let i := s - 2
  have hi_eq : ∀ t : ℕ, b (2 ^ i + t * 2 ^ (i + 1)) = s := fun t => by
    dsimp [b]; rw [v2_ap i t]; omega
  apply entropy_lt_one_of_ap_survival hB2 hs2 Nat.one_le_two_pow Nat.one_le_two_pow
  intro t
  set k := 2 ^ i + t * 2 ^ (i + 1)
  have hk1 : 1 ≤ k := Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _)
  have hbk : b k = s := hi_eq t
  have hpos_tr : 0 < transW B (lamScale B (b k) k)
      ((Qscale B (b k) k : ℝ) * L ω (k - 1)) (childD (k - 1) (nodeA ω (k - 1)) (ω (k - 1))) := by
    have hrew : k - 1 + 1 = k := by omega
    cases hbit : ω (k - 1)
    · simpa [hrew, L] using (hchild_spec (k - 1) (nodeA ω (k - 1))).2.2.2.1
    · simpa [hrew, L] using (hchild_spec (k - 1) (nodeA ω (k - 1))).2.2.2.2
  have hpmf_pos : 0 < treePmf B b (k - 1) (L ω (k - 1)) 1 (childD (k - 1) (nodeA ω (k - 1)) (ω (k - 1))) := by
    have hd_lt : childD (k - 1) (nodeA ω (k - 1)) (ω (k - 1)) < B := by
      cases ω (k - 1) <;> [exact (hchild_spec _ _).1; exact (hchild_spec _ _).2.1]
    unfold treePmf
    rw [Nat.div_eq_of_lt hd_lt, Nat.mod_eq_of_lt hd_lt]
    simp only [treePmf, ↓reduceIte, one_mul, Nat.cast_zero, zero_div, add_zero]
    have hrew : k - 1 + 1 = k := by omega
    rwa [hrew]
  have hsurv := treePmf_survival hB100 hb2 (k - 1) (L ω (k - 1)) 1
    (childD (k - 1) (nodeA ω (k - 1)) (ω (k - 1))) hpmf_pos k (by omega) (by omega)
    (cantorLimit L ω)
  have hmem := hcantor.1 ω k
  have hrew : k - 1 + 1 = k := by omega
  rw [← hrew, hL_shift, hR_shift] at hmem
  rw [hrew] at hmem
  rw [hbk] at hsurv
  rw [hrew] at hsurv
  exact hsurv hmem.1 hmem.2

/-! ### 4. Case 3: `R.Nonempty` and `S.Nonempty` (General Partition via Proportional-Step Cantor Tree) -/

lemma problem2_case_both_nonempty {R S : Set ℕ} (hPart : IsValidBasePartition R S)
    (hR_ne : R.Nonempty) (hS_ne : S.Nonempty) :
    ¬ ({ξ : ℝ | (∀ r ∈ R, IsNormalToBase r ξ) ∧ (∀ s ∈ S, entropy s ξ < 1)}).Countable := by
  classical
  have hR_ge2 : ∀ r ∈ R, 2 ≤ r := fun r hr => by
    have : r ∈ R ∪ S := Or.inl hr; rw [hPart.1] at this; exact this
  have hS_ge2 : ∀ s ∈ S, 2 ≤ s := fun s hs => by
    have : s ∈ R ∪ S := Or.inr hs; rw [hPart.1] at this; exact this
  have hIndep_RS : ∀ r ∈ R, ∀ s ∈ S, ¬ MultDependent r s := fun r hr s hs hdep => by
    have hmem : s ∈ R := (hPart.2.2 r s (hR_ge2 r hr) (hS_ge2 s hs) hdep).mp hr
    exact Set.disjoint_left.mp hPart.2.1 hmem hs
  obtain ⟨r₀, hr₀⟩ := hR_ne
  obtain ⟨s₀, hs₀⟩ := hS_ne
  let B : ℕ := s₀ ^ 24
  have hB : 10 ^ 7 ≤ B := by
    have h1 : 2 ^ 24 ≤ s₀ ^ 24 := Nat.pow_le_pow_left (hS_ge2 s₀ hs₀) 24
    have h2 : 10 ^ 7 ≤ 2 ^ 24 := by norm_num
    exact le_trans h2 h1
  have hB2 : 2 ≤ B := by omega
  have hB100 : 100 ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  have hIndep_RB : ∀ r ∈ R, ¬ MultDependent r B := by
    rintro r hr ⟨m, n, hm, hn, hpow⟩
    apply hIndep_RS r hr s₀ hs₀
    exact ⟨m, 24 * n, hm, by omega, by rw [hpow]; dsimp [B]; rw [← pow_mul, Nat.mul_comm]⟩
  -- Surjection `s_enum : ℕ → ℕ` onto `S` with `s_enum 0 = s₀` and `∀ s ∈ S, s_enum s = s`
  let s_enum : ℕ → ℕ := fun n => if n ∈ S then n else s₀
  have hs_enum_mem : ∀ n, s_enum n ∈ S := fun n => by
    dsimp [s_enum]; split_ifs with h <;> assumption
  have hs_enum_zero : s_enum 0 = s₀ := by
    dsimp [s_enum]; rw [if_neg fun h => by have := hS_ge2 0 h; omega]
  -- Phase `p ≥ 1` finite sets and parameters
  let S_phase : ℕ → Finset ℕ := fun p => (Finset.range p).image s_enum
  let R_phase : ℕ → Finset ℕ := fun p => insert r₀ ((Finset.Icc 2 (p + 1)).filter (· ∈ R))
  let ρ_phase : ℕ → ℝ := fun p => (1 / 2 : ℝ) ^ (p + 2)
  have hstage : ∀ p : ℕ, 1 ≤ p →
      ∃ K_min : ℕ, 2 ≤ K_min ∧
        ∀ (K₀ ΔK : ℕ) (a₀ : ℤ) (b_loc : ℕ → ℕ),
          K_min ≤ K₀ → (ρ_phase p / 2) * (K₀ : ℝ) ≤ (ΔK : ℝ) → (ΔK : ℝ) ≤ ρ_phase p * (K₀ : ℝ) →
          (∀ k, b_loc k ∈ S_phase p) →
          ∃ m₀ m₁ : ℕ, m₀ < B ^ ΔK ∧ m₁ < B ^ ΔK ∧
            m₀ / B ^ (ΔK - 1) + 2 ≤ m₁ / B ^ (ΔK - 1) ∧
            0 < treePmf B b_loc K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) ΔK m₀ ∧
            0 < treePmf B b_loc K₀ ((a₀ : ℝ) / (B : ℝ) ^ K₀) ΔK m₁ ∧
            ∀ m ∈ ({m₀, m₁} : Finset ℕ),
              ∀ x ∈ Set.Icc ((a₀ : ℝ) / (B : ℝ) ^ K₀ + (m : ℝ) / (B : ℝ) ^ (K₀ + ΔK))
                            ((a₀ : ℝ) / (B : ℝ) ^ K₀ + ((m : ℝ) + 1) / (B : ℝ) ^ (K₀ + ΔK)),
                ∀ r ∈ R_phase p, ∀ t ∈ Finset.Icc 1 p,
                  ‖(∑ n ∈ Finset.Ico ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
                      ⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊,
                    e ((t : ℝ) * (r : ℝ) ^ n * x)) /
                    (((⌈((K₀ + ΔK : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
                      ⌈(K₀ : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) : ℂ)‖ < (1 / 2 : ℝ) ^ p := by
    intro p hp
    have hSge : ∀ s ∈ S_phase p, 2 ≤ s := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; exact hS_ge2 _ (hs_enum_mem i)
    have hRne' : (R_phase p).Nonempty := ⟨r₀, Finset.mem_insert_self _ _⟩
    have hRmem : ∀ r ∈ R_phase p, r ∈ R := fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hr₀
      · exact (Finset.mem_filter.mp hr').2
    have hRge : ∀ r ∈ R_phase p, 2 ≤ r := fun r hr => hR_ge2 r (hRmem r hr)
    have hInd : ∀ r ∈ R_phase p, ∀ g ∈ insert B (S_phase p), ¬ MultDependent r g := by
      intro r hr g hg
      rcases Finset.mem_insert.mp hg with rfl | hgS
      · exact hIndep_RB r (hRmem r hr)
      · rcases Finset.mem_image.mp hgS with ⟨i, _, rfl⟩
        exact hIndep_RS r (hRmem r hr) _ (hs_enum_mem i)
    exact finite_stage_good_children hB hSge hRne' hRge hInd hp
      (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      (by dsimp [ρ_phase]; positivity)
      (by dsimp [ρ_phase]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  let K_req : ℕ → ℕ := fun p =>
    if hp : 1 ≤ p then max (Classical.choose (hstage p hp)) (2 ^ (p + 4) * (p + 3)) else 2 ^ 5
  -- Phase `p ≥ 1` takes `N_phase p` proportional steps so that upon entering Phase `p + 1`, `stepK ≥ K_req (p + 1)`
  let N_phase : ℕ → ℕ := fun p => K_req (p + 1) + 1
  let phaseStart : ℕ → ℕ := fun p => Nat.rec 0 (fun k acc => acc + N_phase (k + 1)) p
  have hps_succ : ∀ p, phaseStart (p + 1) = phaseStart p + N_phase (p + 1) := fun _ => rfl
  have hps_mono : StrictMono phaseStart := strictMono_nat_of_lt_succ fun p => by
    rw [hps_succ]; dsimp [N_phase]; omega
  have hex_phase : ∀ m : ℕ, ∃ p : ℕ, m < phaseStart p := fun m => ⟨m + 1, by
    have hle : m + 1 ≤ phaseStart (m + 1) := hps_mono.id_le (m + 1); omega⟩
  let phaseOf : ℕ → ℕ := fun m =>
    @Nat.find (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
  have hph_ge1 : ∀ m, 1 ≤ phaseOf m := by
    intro m
    have hlt : m < phaseStart (phaseOf m) :=
      @Nat.find_spec (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
    by_contra h0; have h' : phaseOf m = 0 := by omega
    rw [h'] at hlt; simp [phaseStart] at hlt
  have hph_lt : ∀ m, m < phaseStart (phaseOf m) := fun m =>
    @Nat.find_spec (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
  have hph_ge : ∀ m, phaseStart (phaseOf m - 1) ≤ m := fun m =>
    le_of_not_gt fun hlt =>
      @Nat.find_min (fun p => m < phaseStart p) (fun p => Nat.decLt m (phaseStart p)) (hex_phase m)
        (phaseOf m - 1) (by have h1 : 1 ≤ phaseOf m := hph_ge1 m; dsimp only [phaseOf] at h1 ⊢; omega) hlt
  have hph_at_start : ∀ p, 1 ≤ p → ∀ m, phaseStart (p - 1) ≤ m → p ≤ phaseOf m := by
    intro p hp m hm; by_contra hlt; push Not at hlt
    have h2 := hps_mono.monotone (by omega : phaseOf m ≤ p - 1)
    have := hph_lt m; omega
  -- Proportional depth sequence `stepK m`
  let stepK : ℕ → ℕ := fun m =>
    Nat.rec (K_req 1) (fun k acc => acc + ⌊ρ_phase (phaseOf k) * (acc : ℝ)⌋₊) m
  let stepΔ : ℕ → ℕ := fun m => ⌊ρ_phase (phaseOf m) * (Nat.cast (stepK m) : ℝ)⌋₊
  have hK_succ : ∀ m, stepK (m + 1) = stepK m + stepΔ m := fun _ => rfl
  -- Prove simultaneously by induction on `m` that `K_req (phaseOf m) ≤ stepK m` and `1 ≤ stepΔ m`!
  have hK_inv : ∀ m : ℕ, K_req (phaseOf m) ≤ stepK m ∧ stepK 0 + m ≤ stepK m := by
    intro m
    induction m with
    | zero =>
      have hp0 : phaseOf 0 = 1 := by
        have h1 := hph_ge1 0
        have h2 : 0 < phaseStart 1 := by
          change 0 < phaseStart (0 + 1); rw [hps_succ]; dsimp [phaseStart, N_phase]; omega
        have h3 : phaseOf 0 ≤ 1 :=
          @Nat.find_min' (fun p => 0 < phaseStart p) (fun p => Nat.decLt 0 (phaseStart p)) (hex_phase 0) 1 h2
        omega
      rw [hp0]; exact ⟨le_rfl, by simp⟩
    | succ m ih =>
      have hstep_pos : 1 ≤ stepΔ m := by
        set p := phaseOf m
        have hp1 : 1 ≤ p := hph_ge1 m
        have hK_big : 2 ^ (p + 4) * (p + 3) ≤ stepK m := by
          have := ih.1; dsimp [K_req] at this; rw [dif_pos hp1] at this
          exact le_trans (le_max_right _ _) this
        have hge2 : 2 ≤ ρ_phase p * (Nat.cast (stepK m) : ℝ) := by
          dsimp [ρ_phase]
          have h1 : (2 : ℝ) ^ (p + 4) ≤ (Nat.cast (stepK m) : ℝ) := by
            have : 2 ^ (p + 4) ≤ stepK m := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hK_big
            exact_mod_cast this
          have h2 : (1 / 2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ (p + 4) = 4 := by
            calc (1 / 2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ (p + 4)
                = (1 / 2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ 2) := by
                  rw [← pow_add, show p + 2 + 2 = p + 4 by omega]
              _ = ((1 / 2 : ℝ) * 2) ^ (p + 2) * (2 : ℝ) ^ 2 := by rw [← mul_assoc, ← mul_pow]
              _ = 4 := by norm_num
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 2) by positivity]
        have hfl : 1 < ρ_phase p * (Nat.cast (stepK m) : ℝ) := by linarith
        exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hfl.le).ne'
      have hlin : stepK 0 + (m + 1) ≤ stepK (m + 1) := by rw [hK_succ]; omega
      refine ⟨?_, hlin⟩
      by_cases hsame : phaseOf (m + 1) = phaseOf m
      · rw [hsame, hK_succ]; omega
      · -- Phase advanced: `m + 1 = phaseStart (phaseOf (m + 1) - 1)`, so `m + 1 ≥ N_phase (phaseOf (m + 1) - 1) ≥ K_req (phaseOf (m + 1))`!
        have hp_gt : phaseOf m < phaseOf (m + 1) := by
          have hle : phaseOf m ≤ phaseOf (m + 1) := by
            by_contra hgt; push Not at hgt
            have := hps_mono.monotone (by omega : phaseOf (m + 1) ≤ phaseOf m - 1)
            have := hph_lt (m + 1); have := hph_ge m; omega
          omega
        have hp2 : 2 ≤ phaseOf (m + 1) := by have := hph_ge1 m; omega
        have hstart_le : phaseStart (phaseOf (m + 1) - 1) ≤ m + 1 := hph_ge (m + 1)
        have hN_le : N_phase (phaseOf (m + 1) - 1) ≤ phaseStart (phaseOf (m + 1) - 1) := by
          have heq : phaseOf (m + 1) - 1 = (phaseOf (m + 1) - 2) + 1 := by omega
          conv_rhs => rw [heq, hps_succ]
          have : (phaseOf (m + 1) - 2) + 1 = phaseOf (m + 1) - 1 := by omega
          rw [this]; omega
        have hKreq_le : K_req (phaseOf (m + 1)) ≤ N_phase (phaseOf (m + 1) - 1) := by
          dsimp [N_phase]; have : phaseOf (m + 1) - 1 + 1 = phaseOf (m + 1) := by omega
          rw [this]; omega
        omega
  have hstepΔ_ge1 : ∀ m, 1 ≤ stepΔ m := fun m => by
    have h1 := (hK_inv (m + 1)).2
    have h2 : stepK m < stepK (m + 1) := by
      -- Prove directly from `K_req (phaseOf m) ≤ stepK m`
      set p := phaseOf m
      have hp1 : 1 ≤ p := hph_ge1 m
      have hK_big : 2 ^ (p + 4) * (p + 3) ≤ stepK m := by
        have := (hK_inv m).1; dsimp [K_req] at this; rw [dif_pos hp1] at this
        exact le_trans (le_max_right _ _) this
      have hge2 : 2 ≤ ρ_phase p * (stepK m : ℝ) := by
        dsimp [ρ_phase]
        have h1' : (2 : ℝ) ^ (p + 4) ≤ (stepK m : ℝ) := by
          have : 2 ^ (p + 4) ≤ stepK m := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hK_big
          exact_mod_cast this
        have h2' : (1 / 2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ (p + 4) = 4 := by
          calc (1 / 2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ (p + 4)
              = (1 / 2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ 2) := by
                rw [← pow_add, show p + 2 + 2 = p + 4 by omega]
            _ = ((1 / 2 : ℝ) * 2) ^ (p + 2) * (2 : ℝ) ^ 2 := by rw [← mul_assoc, ← mul_pow]
            _ = 4 := by norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 2) by positivity]
      have : 1 ≤ stepΔ m := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
      rw [hK_succ]; omega
    rw [hK_succ] at h2; omega
  have hK_mono : StrictMono stepK := strictMono_nat_of_lt_succ fun m => by
    rw [hK_succ]; have := hstepΔ_ge1 m; omega
  -- Define global fixed 2-adic schedule `b : ℕ → ℕ`
  have hex_k : ∀ k : ℕ, ∃ m : ℕ, k ≤ stepK m := fun k => ⟨k, by
    have := (hK_inv k).2; omega⟩
  let levelStep : ℕ → ℕ := fun k =>
    @Nat.find (fun m => k ≤ stepK m) (fun m => Nat.decLe k (stepK m)) (hex_k k)
  let b : ℕ → ℕ := fun k =>
    @ite ℕ (k ≤ stepK 0) (Nat.decLe k (stepK 0)) s₀
      (@ite ℕ (v2 k < phaseOf (levelStep k - 1)) (Nat.decLt (v2 k) (phaseOf (levelStep k - 1)))
        (s_enum (v2 k)) s₀)
  have hb_in_S : ∀ k, b k ∈ S := by
    intro k; dsimp only [b]
    rcases Classical.em (k ≤ stepK 0) with h1 | h1
    · rw [if_pos h1]; exact hs₀
    · rw [if_neg h1]
      rcases Classical.em (v2 k < phaseOf (levelStep k - 1)) with h2 | h2
      · rw [if_pos h2]; exact hs_enum_mem _
      · rw [if_neg h2]; exact hs₀
  have hb2 : ∀ k, 2 ≤ b k := fun k => hS_ge2 (b k) (hb_in_S k)
  have hb_on_step : ∀ m k, stepK m < k → k ≤ stepK (m + 1) → b k ∈ S_phase (phaseOf m) := by
    intro m k hk1 hk2
    have hgt0 : ¬ k ≤ stepK 0 := by have := hK_mono.monotone (Nat.zero_le m); omega
    have hls : levelStep k = m + 1 := by
      apply le_antisymm
      · exact @Nat.find_min' (fun n => k ≤ stepK n) (fun n => Nat.decLe k (stepK n)) (hex_k k) (m + 1) hk2
      · by_contra hlt; push Not at hlt
        have hle_m : levelStep k ≤ m := by omega
        have hspec : k ≤ stepK (levelStep k) :=
          @Nat.find_spec (fun n => k ≤ stepK n) (fun n => Nat.decLe k (stepK n)) (hex_k k)
        have := le_trans hspec (hK_mono.monotone hle_m)
        omega
    dsimp [b]; rw [if_neg hgt0, hls, Nat.add_sub_cancel]
    split_ifs with hv
    · exact Finset.mem_image.mpr ⟨v2 k, Finset.mem_range.mpr hv, rfl⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hph_ge1 m), hs_enum_zero⟩
  -- For every `m` and `a₀`, apply `hstage` with localized schedule `b_loc` agreeing with `b` on `(stepK m, stepK (m+1)]`!
  have hstep_child : ∀ m : ℕ, ∀ a₀ : ℤ,
      ∃ m₀ m₁ : ℕ, m₀ < B ^ (stepΔ m) ∧ m₁ < B ^ (stepΔ m) ∧
        m₀ / B ^ (stepΔ m - 1) + 2 ≤ m₁ / B ^ (stepΔ m - 1) ∧
        0 < treePmf B b (stepK m) ((a₀ : ℝ) / (B : ℝ) ^ (stepK m)) (stepΔ m) m₀ ∧
        0 < treePmf B b (stepK m) ((a₀ : ℝ) / (B : ℝ) ^ (stepK m)) (stepΔ m) m₁ ∧
        ∀ m' ∈ ({m₀, m₁} : Finset ℕ),
          ∀ x ∈ Set.Icc ((a₀ : ℝ) / (B : ℝ) ^ (stepK m) + (m' : ℝ) / (B : ℝ) ^ (stepK m + stepΔ m))
                        ((a₀ : ℝ) / (B : ℝ) ^ (stepK m) + ((m' : ℝ) + 1) / (B : ℝ) ^ (stepK m + stepΔ m)),
            ∀ r ∈ R_phase (phaseOf m), ∀ t ∈ Finset.Icc 1 (phaseOf m),
              ‖(∑ n ∈ Finset.Ico ⌈(Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
                  ⌈((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊,
                e ((t : ℝ) * (r : ℝ) ^ n * x)) /
                (((⌈((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ -
                  ⌈(Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ : ℕ) : ℝ) : ℂ)‖ < (1 / 2 : ℝ) ^ (phaseOf m) := by
    intro m a₀
    set p := phaseOf m
    have hp1 : 1 ≤ p := hph_ge1 m
    have hK_req_le : K_req p ≤ stepK m := (hK_inv m).1
    have hK_min_le : Classical.choose (hstage p hp1) ≤ stepK m := by
      dsimp [K_req] at hK_req_le; rw [dif_pos hp1] at hK_req_le
      exact le_trans (le_max_left _ _) hK_req_le
    have hK_pow_le : 2 ^ (p + 4) * (p + 3) ≤ stepK m := by
      dsimp [K_req] at hK_req_le; rw [dif_pos hp1] at hK_req_le
      exact le_trans (le_max_right _ _) hK_req_le
    have hΔ_hi : (stepΔ m : ℝ) ≤ ρ_phase p * (Nat.cast (stepK m) : ℝ) := by
      dsimp only [stepΔ]
      exact Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
    have hΔ_lo : (ρ_phase p / 2) * (Nat.cast (stepK m) : ℝ) ≤ (stepΔ m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (ρ_phase p * (Nat.cast (stepK m) : ℝ))
      have hge1 : 1 ≤ (ρ_phase p / 2) * (Nat.cast (stepK m) : ℝ) := by
        dsimp [ρ_phase]
        have h1 : (2 : ℝ) ^ (p + 4) ≤ (Nat.cast (stepK m) : ℝ) := by
          exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by omega)) hK_pow_le
        have h2 : ((1 / 2 : ℝ) ^ (p + 2) / 2) * (2 : ℝ) ^ (p + 4) = 2 := by
          calc ((1 / 2 : ℝ) ^ (p + 2) / 2) * (2 : ℝ) ^ (p + 4)
              = ((1 / 2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ 2)) / 2 := by
                rw [← pow_add, show p + 2 + 2 = p + 4 by omega]; ring
            _ = (((1 / 2 : ℝ) * 2) ^ (p + 2) * (2 : ℝ) ^ 2) / 2 := by rw [← mul_assoc, ← mul_pow]
            _ = 2 := by norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 2) / 2 by positivity]
      dsimp only [stepΔ]; linarith
    let b_loc : ℕ → ℕ := fun k =>
      @ite ℕ (stepK m < k ∧ k ≤ stepK (m + 1))
        (@instDecidableAnd _ _ (Nat.decLt (stepK m) k) (Nat.decLe k (stepK (m + 1)))) (b k) s₀
    have hb_loc_mem : ∀ k, b_loc k ∈ S_phase p := by
      intro k; dsimp only [b_loc]
      rcases Classical.em (stepK m < k ∧ k ≤ stepK (m + 1)) with hk | hk
      · rw [if_pos hk]; exact hb_on_step m k hk.1 hk.2
      · rw [if_neg hk]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp1, hs_enum_zero⟩
    obtain ⟨m₀, m₁, hm₀, hm₁, hsep, hp₀, hp₁, hweyl⟩ :=
      (Classical.choose_spec (hstage p hp1)).2 (stepK m) (stepΔ m) a₀ b_loc hK_min_le hΔ_lo hΔ_hi hb_loc_mem
    have hcongr : ∀ m', treePmf B b_loc (stepK m) ((a₀ : ℝ) / (B : ℝ) ^ (stepK m)) (stepΔ m) m' =
        treePmf B b (stepK m) ((a₀ : ℝ) / (B : ℝ) ^ (stepK m)) (stepΔ m) m' :=
      treePmf_congr (stepΔ m) (fun k hk1 hk2 => by
        dsimp [b_loc]; rw [hK_succ]; exact if_pos ⟨hk1, hk2⟩)
    rw [hcongr m₀] at hp₀; rw [hcongr m₁] at hp₁
    exact ⟨m₀, m₁, hm₀, hm₁, hsep, hp₀, hp₁, hweyl⟩
  -- Build the Cantor tree
  let childM : ℕ → ℤ → Bool → ℕ := fun m a₀ bit =>
    if bit then Classical.choose (Classical.choose_spec (hstep_child m a₀))
    else Classical.choose (hstep_child m a₀)
  let nodeA : (ℕ → Bool) → ℕ → ℤ := fun ω m =>
    Nat.rec 0 (fun k a => a * (B ^ (stepΔ k) : ℤ) + (childM k a (ω k) : ℤ)) m
  have hnodeA_succ : ∀ ω m, nodeA ω (m + 1) =
      nodeA ω m * (B ^ (stepΔ m) : ℤ) + (childM m (nodeA ω m) (ω m) : ℤ) := fun _ _ => rfl
  let L : (ℕ → Bool) → ℕ → ℝ := fun ω m => (Int.cast (nodeA ω m) : ℝ) / (B : ℝ) ^ (stepK m)
  let R : (ℕ → Bool) → ℕ → ℝ := fun ω m => ((Int.cast (nodeA ω m) : ℝ) + 1) / (B : ℝ) ^ (stepK m)
  have hL_eq_shift : ∀ ω m, L ω (m + 1) =
      L ω m + (childM m (nodeA ω m) (ω m) : ℝ) / (B : ℝ) ^ (stepK m + stepΔ m) := by
    intro ω m; dsimp [L]; rw [hnodeA_succ, hK_succ]; push_cast; rw [pow_add]
    field_simp [show (B : ℝ) ^ (stepK m) ≠ 0 by positivity, show (B : ℝ) ^ (stepΔ m) ≠ 0 by positivity]
  have hR_eq_shift : ∀ ω m, R ω (m + 1) =
      L ω m + ((childM m (nodeA ω m) (ω m) : ℝ) + 1) / (B : ℝ) ^ (stepK m + stepΔ m) := by
    intro ω m; dsimp [L, R]; rw [hnodeA_succ, hK_succ]; push_cast; rw [pow_add]
    field_simp [show (B : ℝ) ^ (stepK m) ≠ 0 by positivity, show (B : ℝ) ^ (stepΔ m) ≠ 0 by positivity]; ring
  have hnodeA_pref : ∀ ω₁ ω₂ m, (∀ i < m, ω₁ i = ω₂ i) → nodeA ω₁ m = nodeA ω₂ m := by
    intro ω₁ ω₂ m hpref; induction m with
    | zero => rfl
    | succ m ih => rw [hnodeA_succ, hnodeA_succ, ih (fun i hi => hpref i (by omega)), hpref m (by omega)]
  have hcantor := cantorLimit_mem_and_inj L R
    (fun ω m => by rw [hL_eq_shift]; linarith [show (0 : ℝ) ≤ (childM m (nodeA ω m) (ω m) : ℝ) / (B : ℝ) ^ (stepK m + stepΔ m) by positivity])
    (fun ω m => by
      rw [hR_eq_shift]; dsimp [L, R]
      have hs := Classical.choose_spec (Classical.choose_spec (hstep_child m (nodeA ω m)))
      have hlt : childM m (nodeA ω m) (ω m) < B ^ (stepΔ m) := by
        cases ω m <;> [exact hs.1; exact hs.2.1]
      have hle : (childM m (nodeA ω m) (ω m) : ℝ) + 1 ≤ (B : ℝ) ^ (stepΔ m) := by exact_mod_cast hlt
      have hdiv : ((childM m (nodeA ω m) (ω m) : ℝ) + 1) / (B : ℝ) ^ (stepK m + stepΔ m) ≤
          1 / (B : ℝ) ^ (stepK m) := by
        rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (B : ℝ) ^ (stepK m) by positivity]
      have hadd : (nodeA ω m : ℝ) / (B : ℝ) ^ (stepK m) + 1 / (B : ℝ) ^ (stepK m) =
          ((nodeA ω m : ℝ) + 1) / (B : ℝ) ^ (stepK m) := by ring
      linarith)
    (fun ω m => div_lt_div_of_pos_right (by linarith) (by positivity))
    (fun ω₁ ω₂ m hpref h1 h2 => by
      have ha_eq := hnodeA_pref ω₁ ω₂ m hpref
      rw [hR_eq_shift, hL_eq_shift, h1, h2]; dsimp [L]; rw [ha_eq]
      have hsep := (Classical.choose_spec (Classical.choose_spec (hstep_child m (nodeA ω₂ m)))).2.2.1
      have hq_pos : 0 < B ^ (stepΔ m - 1) := by positivity
      have hlt_nat : childM m (nodeA ω₂ m) false + 1 < childM m (nodeA ω₂ m) true := by
        set q := B ^ (stepΔ m - 1)
        set c₀ := childM m (nodeA ω₂ m) false
        set c₁ := childM m (nodeA ω₂ m) true
        have hsep' : c₀ / q + 2 ≤ c₁ / q := by dsimp [c₀, c₁, childM]; exact hsep
        have hmul : q * (c₀ / q + 2) ≤ q * (c₁ / q) := Nat.mul_le_mul_left q hsep'
        rw [Nat.mul_add] at hmul
        have h1' := Nat.div_add_mod c₀ q
        have h2' := Nat.mod_lt c₀ hq_pos
        have h3' := Nat.div_add_mod c₁ q
        omega
      have hlt_R : (childM m (nodeA ω₂ m) false : ℝ) + 1 < (childM m (nodeA ω₂ m) true : ℝ) := by
        exact_mod_cast hlt_nat
      linarith [div_lt_div_of_pos_right hlt_R (by positivity : (0 : ℝ) < (B : ℝ) ^ (stepK m + stepΔ m))])
  apply uncountable_of_inj_nat_bool (cantorLimit L) _ hcantor.2
  intro ω
  constructor
  · -- Part 1: Normality to every `r ∈ R`
    intro r hr
    have hr2 : 2 ≤ r := hR_ge2 r hr
    apply isNormalToBase_of_weyl r hr2 (cantorLimit L ω)
    intro t ht
    let b_seq : ℕ → ℕ := fun m => ⌈(Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊
    have hlog_pos : 0 < Real.logb (r : ℝ) (B : ℝ) :=
      Real.logb_pos (by exact_mod_cast (by omega : 1 < r)) (by exact_mod_cast (by omega : 1 < B))
    have hlog_gt : 1 / (r : ℝ) < Real.logb (r : ℝ) (B : ℝ) := inv_lt_logb_of_ge_four hB4 hr2
    simp_rw [← mul_assoc]
    apply tendsto_weyl_of_blocks (fun n => e ((t : ℝ) * (r : ℝ) ^ n * cantorLimit L ω))
      (fun n => by rw [norm_e]) b_seq
    · rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((M : ℝ) / Real.logb (r : ℝ) (B : ℝ))
      refine ⟨m₀, fun m hm => ?_⟩
      have h1 : (M : ℝ) / Real.logb (r : ℝ) (B : ℝ) < (Nat.cast (stepK m) : ℝ) :=
        lt_of_lt_of_le hm₀ (by exact_mod_cast le_trans hm (by have := (hK_inv m).2; omega))
      have h2 : (M : ℝ) < (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ) := (div_lt_iff₀ hlog_pos).mp h1
      have h3 : (M : ℝ) < (b_seq m : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil _)
      exact_mod_cast h3.le
    · intro ε hε
      have ht0 : Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨p_eps, hp_eps⟩ := (ht0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      let p₀ := max (max r (max t 2)) p_eps
      have hp₀_ge2 : 2 ≤ p₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
      refine ⟨phaseStart (p₀ - 1), fun m hm => ?_⟩
      have hp_ge : p₀ ≤ phaseOf m := hph_at_start p₀ (by omega) m hm
      set p := phaseOf m
      have hp1 : 1 ≤ p := by omega
      have hr_mem : r ∈ R_phase p := by
        dsimp [R_phase]; apply Finset.mem_insert_of_mem
        rw [Finset.mem_filter, Finset.mem_Icc]
        have : r ≤ p₀ := le_trans (le_max_left _ _) (le_max_left _ _)
        exact ⟨⟨hr2, by omega⟩, hr⟩
      have ht_mem : t ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨ht, by
        have : t ≤ p₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _); omega⟩
      have hK_pow_le : 2 ^ (p + 4) * (p + 3) ≤ stepK m := by
        have := (hK_inv m).1; dsimp [K_req] at this; rw [dif_pos hp1] at this
        exact le_trans (le_max_right _ _) this
      have hK_pos : 0 < stepK m := by
        have h1 : 1 ≤ 2 ^ (p + 4) := Nat.one_le_two_pow
        have h2 : 2 ^ (p + 4) ≤ 2 ^ (p + 4) * (p + 3) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hbm_pos : 0 < b_seq m := Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hK_pos) hlog_pos)
      have hΔ_lo : (ρ_phase p / 2) * (Nat.cast (stepK m) : ℝ) ≤ (stepΔ m : ℝ) := by
        have hfl := Nat.lt_floor_add_one (ρ_phase p * (Nat.cast (stepK m) : ℝ))
        have hge1 : 1 ≤ (ρ_phase p / 2) * (Nat.cast (stepK m) : ℝ) := by
          dsimp [ρ_phase]
          have h1 : (2 : ℝ) ^ (p + 4) ≤ (Nat.cast (stepK m) : ℝ) := by
            exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (by omega)) hK_pow_le
          have h2 : ((1 / 2 : ℝ) ^ (p + 2) / 2) * (2 : ℝ) ^ (p + 4) = 2 := by
            calc ((1 / 2 : ℝ) ^ (p + 2) / 2) * (2 : ℝ) ^ (p + 4)
                = ((1 / 2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ 2)) / 2 := by
                  rw [← pow_add, show p + 2 + 2 = p + 4 by omega]; ring
              _ = (((1 / 2 : ℝ) * 2) ^ (p + 2) * (2 : ℝ) ^ 2) / 2 := by rw [← mul_assoc, ← mul_pow]
              _ = 2 := by norm_num
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 2) / 2 by positivity]
        dsimp only [stepΔ]; linarith
      have hΔ_hi : (stepΔ m : ℝ) ≤ ρ_phase p * (Nat.cast (stepK m) : ℝ) := by
        dsimp only [stepΔ]
        exact Nat.floor_le (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      have hr_le_p1 : (r : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by
        have : r ≤ p₀ := le_trans (le_max_left _ _) (le_max_left _ _); exact_mod_cast (by omega : r ≤ p + 1)
      have hK_log_ge : (2 : ℝ) ^ (p + 4) ≤ (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ) := by
        have hK_R : (2 : ℝ) ^ (p + 4) * ((p + 3 : ℕ) : ℝ) ≤ (Nat.cast (stepK m) : ℝ) := by exact_mod_cast hK_pow_le
        have hinv : 1 / ((p + 3 : ℕ) : ℝ) ≤ Real.logb (r : ℝ) (B : ℝ) :=
          le_trans (one_div_le_one_div_of_le (by positivity) (by push_cast at hr_le_p1 ⊢; linarith)) hlog_gt.le
        calc (2 : ℝ) ^ (p + 4) = ((2 : ℝ) ^ (p + 4) * ((p + 3 : ℕ) : ℝ)) * (1 / ((p + 3 : ℕ) : ℝ)) := by
              field_simp [show ((p + 3 : ℕ) : ℝ) ≠ 0 by positivity]
          _ ≤ (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ) := mul_le_mul hK_R hinv (by positivity) (by positivity)
      have hbm_lt : b_seq m < b_seq (m + 1) := by
        have hΔlog : 2 ≤ (stepΔ m : ℝ) * Real.logb (r : ℝ) (B : ℝ) := by
          have h1 : (ρ_phase p / 2) * (2 : ℝ) ^ (p + 4) = 2 := by
            dsimp [ρ_phase]
            calc ((1 / 2 : ℝ) ^ (p + 2) / 2) * (2 : ℝ) ^ (p + 4)
                = ((1 / 2 : ℝ) ^ (p + 2) * ((2 : ℝ) ^ (p + 2) * (2 : ℝ) ^ 2)) / 2 := by
                  rw [← pow_add, show p + 2 + 2 = p + 4 by omega]; ring
              _ = (((1 / 2 : ℝ) * 2) ^ (p + 2) * (2 : ℝ) ^ 2) / 2 := by rw [← mul_assoc, ← mul_pow]
              _ = 2 := by norm_num
          calc 2 = (ρ_phase p / 2) * (2 : ℝ) ^ (p + 4) := h1.symm
            _ ≤ (ρ_phase p / 2) * ((Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) :=
                mul_le_mul_of_nonneg_left hK_log_ge (by dsimp [ρ_phase]; positivity)
            _ = ((ρ_phase p / 2) * (Nat.cast (stepK m) : ℝ)) * Real.logb (r : ℝ) (B : ℝ) := by ring
            _ ≤ (stepΔ m : ℝ) * Real.logb (r : ℝ) (B : ℝ) :=
                mul_le_mul_of_nonneg_right hΔ_lo hlog_pos.le
        have hB_ge : ((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ) ≤ (b_seq (m + 1) : ℝ) := by
          dsimp [b_seq]; rw [hK_succ]; exact Nat.le_ceil _
        have hA_lt : (b_seq m : ℝ) < (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
        have hltR : (b_seq m : ℝ) < (b_seq (m + 1) : ℝ) := by push_cast at hB_ge; linarith
        exact_mod_cast hltR
      have hweyl_bd : ‖(∑ n ∈ Finset.Ico (b_seq m) (b_seq (m + 1)),
          e ((t : ℝ) * (r : ℝ) ^ n * cantorLimit L ω)) / ((b_seq (m + 1) - b_seq m : ℕ) : ℂ)‖ ≤ ε := by
        have hcs := (Classical.choose_spec (Classical.choose_spec (hstep_child m (nodeA ω m)))).2.2.2.2.2
        have hcm_mem : childM m (nodeA ω m) (ω m) ∈
            ({Classical.choose (hstep_child m (nodeA ω m)),
              Classical.choose (Classical.choose_spec (hstep_child m (nodeA ω m)))} : Finset ℕ) := by
          cases ω m
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hx_mem : cantorLimit L ω ∈ Set.Icc
            ((Int.cast (nodeA ω m) : ℝ) / (B : ℝ) ^ (stepK m) + (childM m (nodeA ω m) (ω m) : ℝ) / (B : ℝ) ^ (stepK m + stepΔ m))
            ((Int.cast (nodeA ω m) : ℝ) / (B : ℝ) ^ (stepK m) + ((childM m (nodeA ω m) (ω m) : ℝ) + 1) / (B : ℝ) ^ (stepK m + stepΔ m)) := by
          have hm1 := hcantor.1 ω (m + 1)
          rw [hL_eq_shift, hR_eq_shift] at hm1
          exact hm1
        have hlt := hcs _ hcm_mem (cantorLimit L ω) hx_mem r hr_mem t ht_mem
        have hε_le : (1 / 2 : ℝ) ^ p ≤ ε := (hp_eps p (le_trans (le_max_right _ _) hp_ge)).le
        have hcast : (((b_seq (m + 1) - b_seq m : ℕ) : ℝ) : ℂ) = ((b_seq (m + 1) - b_seq m : ℕ) : ℂ) :=
          Complex.ofReal_natCast _
        have hrew : b_seq (m + 1) = ⌈((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ)⌉₊ := rfl
        rw [hrew, ← hcast]
        exact le_trans hlt.le hε_le
      have hratio_bd : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) / (b_seq m : ℝ) ≤ ε := by
        have hA_ge : (Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ) ≤ (b_seq m : ℝ) := Nat.le_ceil _
        have hB_lt : (b_seq (m + 1) : ℝ) < ((stepK m + stepΔ m : ℕ) : ℝ) * Real.logb (r : ℝ) (B : ℝ) + 1 := by
          dsimp [b_seq]; rw [hK_succ]; exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
        have hnum : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) ≤
            ρ_phase p * ((Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) + 1 := by
          rw [Nat.cast_sub hbm_lt.le]; push_cast at hB_lt
          have := mul_le_mul_of_nonneg_right hΔ_hi hlog_pos.le
          linarith
        have h1_le : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 4) * ((Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) := by
          have h1 : (1 / 2 : ℝ) ^ (p + 4) * (2 : ℝ) ^ (p + 4) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 : ℝ) = (1 / 2 : ℝ) ^ (p + 4) * (2 : ℝ) ^ (p + 4) := h1.symm
            _ ≤ (1 / 2 : ℝ) ^ (p + 4) * ((Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) :=
                mul_le_mul_of_nonneg_left hK_log_ge (by positivity)
        have htot_num : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ p * (b_seq m : ℝ) := by
          have hcoef : ρ_phase p + (1 / 2 : ℝ) ^ (p + 4) ≤ (1 / 2 : ℝ) ^ p := by
            dsimp [ρ_phase]
            have : (1 / 2 : ℝ) ^ (p + 2) + (1 / 2 : ℝ) ^ (p + 4) = (5 / 16 : ℝ) * (1 / 2 : ℝ) ^ p := by
              rw [pow_add, pow_add]; ring
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p by positivity]
          calc ((b_seq (m + 1) - b_seq m : ℕ) : ℝ)
              ≤ (ρ_phase p + (1 / 2 : ℝ) ^ (p + 4)) * ((Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) := by linarith
            _ ≤ (1 / 2 : ℝ) ^ p * ((Nat.cast (stepK m) : ℝ) * Real.logb (r : ℝ) (B : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg _) hlog_pos.le)
            _ ≤ (1 / 2 : ℝ) ^ p * (b_seq m : ℝ) := mul_le_mul_of_nonneg_left hA_ge (by positivity)
        have hratio_le : ((b_seq (m + 1) - b_seq m : ℕ) : ℝ) / (b_seq m : ℝ) ≤ (1 / 2 : ℝ) ^ p :=
          (div_le_iff₀ (by exact_mod_cast hbm_pos)).mpr htot_num
        exact le_trans hratio_le (hp_eps p (le_trans (le_max_right _ _) hp_ge)).le
      exact ⟨hbm_pos, hbm_lt, hweyl_bd, hratio_bd⟩
  · -- Part 2: Entropy `< 1` for every `s ∈ S`
    intro s hs
    have hs2 : 2 ≤ s := hS_ge2 s hs
    -- Choose `t_start` so `k₀ := 2^s + t_start * 2^(s + 1) > stepK (phaseStart s)`
    let k_thresh := stepK (phaseStart s)
    let k₀ : ℕ := 2 ^ s + (k_thresh + 1) * 2 ^ (s + 1)
    have hk₀_gt : k_thresh < k₀ := by
      have h1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      have h2 : k_thresh + 1 ≤ (k_thresh + 1) * 2 ^ (s + 1) := Nat.le_mul_of_pos_right _ h1
      dsimp only [k₀]; omega
    apply entropy_lt_one_of_ap_survival hB2 hs2 Nat.one_le_two_pow
      (Nat.le_trans Nat.one_le_two_pow (Nat.le_add_right _ _))
    intro t
    set k := k₀ + t * 2 ^ (s + 1)
    have hk_eq : k = 2 ^ s + ((k_thresh + 1) + t) * 2 ^ (s + 1) := by dsimp [k, k₀]; ring
    have hv2_k : v2 k = s := by rw [hk_eq]; exact v2_ap s _
    have hk_gt_thresh : k_thresh < k := by dsimp [k]; omega
    have hk_gt0 : stepK 0 < k := lt_of_le_of_lt (hK_mono.monotone (Nat.zero_le _)) hk_gt_thresh
    -- Find the unique step `m = levelStep k - 1` covering level `k` (`stepK m < k ≤ stepK (m + 1)`)
    let m := levelStep k - 1
    have hls_pos : 1 ≤ levelStep k := by
      by_contra h0; have heq : levelStep k = 0 := by omega
      have hspec : k ≤ stepK (levelStep k) :=
        @Nat.find_spec (fun n => k ≤ stepK n) (fun n => Nat.decLe k (stepK n)) (hex_k k)
      rw [heq] at hspec; omega
    have hm_succ : m + 1 = levelStep k := by dsimp [m]; omega
    have hk_le : k ≤ stepK (m + 1) := by
      rw [hm_succ]
      exact @Nat.find_spec (fun n => k ≤ stepK n) (fun n => Nat.decLe k (stepK n)) (hex_k k)
    have hk_gt : stepK m < k :=
      lt_of_not_ge fun hle =>
        @Nat.find_min (fun n => k ≤ stepK n) (fun n => Nat.decLe k (stepK n)) (hex_k k) m
          (by have h1 := hls_pos; dsimp only [m, levelStep] at h1 ⊢; omega) hle
    have hm_ge : phaseStart s ≤ m :=
      le_of_not_gt fun hlt => by
        have h1 : m + 1 ≤ phaseStart s := by omega
        have h2 := hK_mono.monotone h1
        dsimp [k_thresh] at hk_gt_thresh; omega
    have hp_gt_s : s < phaseOf m := by
      have := hph_at_start (s + 1) (by omega) m (by rw [Nat.add_sub_cancel]; exact hm_ge)
      omega
    have hbk : b k = s := by
      dsimp only [b]
      rw [if_neg (not_le.mpr hk_gt0)]
      change (if v2 k < phaseOf m then s_enum (v2 k) else s₀) = s
      rw [hv2_k, if_pos hp_gt_s]
      dsimp only [s_enum]; exact if_pos hs
    have hpmf_pos : 0 < treePmf B b (stepK m) (L ω m) (stepΔ m) (childM m (nodeA ω m) (ω m)) := by
      have hs' := Classical.choose_spec (Classical.choose_spec (hstep_child m (nodeA ω m)))
      cases ω m
      · exact hs'.2.2.2.1
      · exact hs'.2.2.2.2.1
    have hsurv := treePmf_survival hB100 hb2 (stepK m) (L ω m) (stepΔ m)
      (childM m (nodeA ω m) (ω m)) hpmf_pos k hk_gt (by rw [← hK_succ]; exact hk_le)
      (cantorLimit L ω)
    have hmem := hcantor.1 ω (m + 1)
    rw [hL_eq_shift, hR_eq_shift] at hmem
    rw [hbk] at hsurv
    exact hsurv hmem.1 hmem.2

/-! ### 5. Main Theorem & Target Declaration -/

theorem problem2_proved : Problem2Statement := by
  intro R S hPart
  by_cases hS : S = ∅
  · subst hS
    have hR_ge2 : ∀ r ∈ R, 2 ≤ r := fun r hr => by
      have : r ∈ R ∪ ∅ := Or.inl hr; rw [hPart.1] at this; exact this
    have heq : {ξ : ℝ | (∀ r ∈ R, IsNormalToBase r ξ) ∧ (∀ s ∈ (∅ : Set ℕ), entropy s ξ < 1)} =
        {ξ : ℝ | ∀ r ∈ R, IsNormalToBase r ξ} := by ext ξ; simp
    rw [heq]
    exact problem2_case_S_empty hR_ge2
  · by_cases hR : R = ∅
    · subst hR
      have hS_ge2 : ∀ s ∈ S, 2 ≤ s := fun s hs => by
        have : s ∈ ∅ ∪ S := Or.inr hs; rw [hPart.1] at this; exact this
      have heq : {ξ : ℝ | (∀ r ∈ (∅ : Set ℕ), IsNormalToBase r ξ) ∧ (∀ s ∈ S, entropy s ξ < 1)} =
          {ξ : ℝ | ∀ s ∈ S, entropy s ξ < 1} := by ext ξ; simp
      rw [heq]
      exact problem2_case_R_empty hS_ge2
    · exact problem2_case_both_nonempty hPart (Set.nonempty_iff_ne_empty.mpr hR)
        (Set.nonempty_iff_ne_empty.mpr hS)

def answer : Bool := true

theorem main_target :
    if answer then Problem2Statement else ¬ Problem2Statement := by
  simp only [answer, ↓reduceIte]
  exact problem2_proved

end BecherBugeaud261209007
