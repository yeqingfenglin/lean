import KahlerRigidity.Weights
import KahlerRigidity.Liouville
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proposition 5.1(ii) in weighted coordinates

We prove the dimension formula for actual entire functions subject to the
weighted growth estimate. The identification of the radius with the distance
of a specific Kähler metric is a separate geometric question.
-/

noncomputable section
namespace KahlerRigidity
open MvPolynomial Filter

variable {σ : Type*} {d : ℕ} {lam : ℝ}

private lemma monomial_bound {a : Option σ →₀ ℕ} {z : Option σ → ℂ} {r : ℝ}
    (hr : ∀ i ∈ a.support, ‖z i‖ ≤ r) (c : ℂ) :
    ‖eval z (monomial a c)‖ ≤ ‖c‖ * r ^ weight a := by
  rw [eval_monomial, norm_mul, Finsupp.prod, norm_prod, weight, Finsupp.sum,
    ← Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i hi
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hr i hi) _

variable [Fintype σ]

private lemma weighted_allowed_monomial (hl : (d : ℝ) - 1 ≤ lam * d)
    {a : Option σ →₀ ℕ} (ha : a ∈ allowed σ d) (c : ℂ) :
    (fun z => eval z (monomial a c)) ∈ weighted σ lam d := by
  refine ⟨‖c‖, norm_nonneg _, fun z => ?_⟩
  have tail (i : σ) : ‖z (some i)‖ ≤ radius lam z :=
    (norm_le_pi_norm (fun j => z (some j)) i).trans (tail_le_radius ..)
  rcases ha with ha | ⟨ha, he⟩
  · rcases le_total (‖z none‖) (radius lam z) with h | h
    · have hb (i : Option σ) (_ : i ∈ a.support) : ‖z i‖ ≤ radius lam z := by
        cases i with
        | none => exact h
        | some i => exact tail i
      exact (monomial_bound hb c).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (radius_one_le ..) ha.le) (norm_nonneg _))
    · have hb (i : Option σ) (_ : i ∈ a.support) : ‖z i‖ ≤ ‖z none‖ := by
        cases i with
        | none => exact le_rfl
        | some i => exact (tail i).trans h
      refine (monomial_bound hb c).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hw : (weight a : ℝ) + 1 ≤ d := by exact_mod_cast ha
      rw [← Real.rpow_natCast]
      refine (Real.rpow_le_rpow_of_exponent_le ((radius_one_le ..).trans h)
        (show (weight a : ℝ) ≤ lam * d by linarith)).trans ?_
      rw [Real.rpow_mul_natCast (norm_nonneg _)]
      exact pow_le_pow_left₀ (by positivity) (first_le_radius ..) _
  · have hb (i : Option σ) (hi : i ∈ a.support) : ‖z i‖ ≤ radius lam z := by
      cases i with
      | none => exact False.elim (Finsupp.mem_support_iff.mp hi he)
      | some i => exact tail i
    exact ha ▸ monomial_bound hb c

/-- Every polynomial with the prescribed support has the required growth. -/
theorem weighted_of_allowed (hl : (d : ℝ) - 1 ≤ lam * d)
    {P : MvPolynomial (Option σ) ℂ} (hp : P ∈ restrictSupport ℂ (allowed σ d)) :
    (fun z => eval z P) ∈ weighted σ lam d := by
  have h := (weighted σ lam d).sum_mem (t := P.support)
    (f := fun a z => eval z (monomial a (coeff a P))) fun a ha =>
      weighted_allowed_monomial hl ((mem_restrictSupport_iff ..).mp hp ha) _
  convert h using 1
  funext z
  rw [Finset.sum_apply, ← map_sum, ← P.as_sum]

private def ray (σ : Type*) (lam t : ℝ) : Option σ → ℂ :=
  fun i => i.elim (t : ℂ) (fun _ => ((t ^ lam : ℝ) : ℂ))

private lemma ray_radius (σ : Type*) [Fintype σ] (hl : 0 ≤ lam) {t : ℝ} (ht : 1 ≤ t) :
    radius lam (ray σ lam t) ≤ t ^ lam := by
  have ht' : 0 ≤ t := by linarith
  refine max_le (Real.one_le_rpow ht hl) (max_le ?_ ?_)
  · simp [ray, Real.norm_eq_abs, abs_of_nonneg ht']
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ t ^ lam)).mpr (fun i => ?_)
    simp [ray, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht' lam)]

omit [Fintype σ] in
private lemma ray_monomial (a : Option σ →₀ ℕ) (c : ℂ) (lam t : ℝ) (ht : 0 < t) :
    ‖eval (ray σ lam t) (monomial a c)‖ =
      ‖c‖ * t ^ ((a none : ℝ) + lam * weight a.some) := by
  rw [eval_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  rw [norm_mul, norm_mul, norm_pow, Finsupp.prod, norm_prod,
    Real.rpow_add ht, Real.rpow_natCast, Real.rpow_mul_natCast ht.le]
  simp only [ray, Option.elim_none, Option.elim_some, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht, abs_of_nonneg (Real.rpow_nonneg ht.le lam),
    Finset.prod_pow_eq_pow_sum, weight, Finsupp.sum]

/-- If a monomial of total degree d contains the distorted coordinate,
its growth on the weighted ray is too fast. -/
private lemma first_exponent_zero (hl : 0 ≤ lam) (hu : lam < 1)
    {a : Option σ →₀ ℕ} (ha : weight a = d) {c : ℂ} (hc : c ≠ 0)
    (hw : (fun z => eval z (monomial a c)) ∈ weighted σ lam d) : a none = 0 := by
  by_contra hne
  obtain ⟨M, hM, hb⟩ := hw
  have hpos : 0 < (1-lam) * a none := mul_pos (sub_pos.mpr hu)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hpos).eventually (eventually_gt_atTop (M / ‖c‖)))).exists
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have h := (hb (ray σ lam t)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (radius_pos ..).le (ray_radius σ hl ht) d) hM)
  dsimp only at h ht'
  have hsum : (d : ℝ) = a none + (weight a.some : ℝ) := by
    exact_mod_cast ha.symm.trans (weight_split a)
  have he : (a none : ℝ) + lam * weight a.some = (1-lam) * a none + lam * d := by
    rw [hsum]
    ring
  rw [ray_monomial _ _ _ _ ht₀, he, Real.rpow_add ht₀, ← mul_assoc,
    Real.rpow_mul_natCast ht₀.le lam d] at h
  have h' := le_of_mul_le_mul_right h (by positivity)
  exact (not_lt_of_ge h') ((div_lt_iff₀' (norm_pos_iff.mpr hc)).mp ht')

/-- Converse inclusion for the weighted model. -/
theorem allowed_of_weighted (hl : 0 ≤ lam) (hu : lam < 1)
    {P : MvPolynomial (Option σ) ℂ} (hd : P.totalDegree ≤ d)
    (hw : (fun z => eval z P) ∈ weighted σ lam d) :
    P ∈ restrictSupport ℂ (allowed σ d) := by
  apply (mem_restrictSupport_iff ..).mpr
  intro a ha
  have hle : weight a ≤ d := (le_totalDegree ha).trans hd
  rcases hle.eq_or_lt with he | h
  · exact Or.inr ⟨he, first_exponent_zero hl hu he (mem_support_iff.mp ha)
      (weighted_monomial_of_weighted hw a)⟩
  · exact Or.inl h

/-- The whole space of weighted entire functions. -/
def weightedEntire (σ : Type*) [Fintype σ] (lam : ℝ) (d : ℕ) :
    Submodule ℂ ((Option σ → ℂ) → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f Set.univ ∧ f ∈ weighted σ lam d}
  zero_mem' := ⟨fun _ _ => analyticAt_const, (weighted ..).zero_mem⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨hf.add hg, (weighted ..).add_mem hf' hg'⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨fun z hz => analyticAt_const.smul (hf z hz), (weighted ..).smul_mem c hf'⟩

/-- Evaluation identifies the polynomial support model with the entire functions. -/
def weightedEquiv (σ : Type*) [Fintype σ] (hl : 0 ≤ lam) (hu : lam < 1)
    (hd : (d : ℝ) - 1 ≤ lam * d) :
    restrictSupport ℂ (allowed σ d) ≃ₗ[ℂ] weightedEntire σ lam d := by
  let L : restrictSupport ℂ (allowed σ d) →ₗ[ℂ] weightedEntire σ lam d :=
    { toFun := fun P => ⟨fun z => eval z P.val,
        AnalyticOnNhd.eval_mvPolynomial P.val,
        weighted_of_allowed hd P.property⟩
      map_add' := fun P Q => Subtype.ext (funext fun z => map_add (eval z) P.val Q.val)
      map_smul' := fun c P => Subtype.ext (funext fun z => smul_eval z P.val c) }
  apply LinearEquiv.ofBijective L
  constructor
  · intro P Q h
    exact Subtype.ext (MvPolynomial.funext fun z => congrFun (congrArg Subtype.val h) z)
  · intro f
    obtain ⟨M, hM, hb⟩ := f.property.2
    have hg : HasGrowth 0 d f.val := by
      refine ⟨M, hM, fun z => (hb z).trans ?_⟩
      rw [dist_zero_left]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radius_pos ..).le
        (radius_le_linear hl hu.le z) d) hM
    obtain ⟨P,hP,he⟩ := polynomial_of_growth f.property.1 hg
    have hw : (fun z => eval z P) ∈ weighted σ lam d := by
      rw [show (fun z => eval z P) = f.val from funext he]
      exact f.property.2
    exact ⟨⟨P, allowed_of_weighted hl hu hP hw⟩, Subtype.ext (funext he)⟩

/-- The exact second-largest value in the analytic growth model of Proposition 5.1(ii). -/
theorem weighted_dimension (σ : Type*) [Fintype σ] (hd : 1 ≤ d)
    (hl : ((d : ℝ) - 1) / d < lam) (hu : lam < 1) :
    Module.finrank ℂ (weightedEntire σ lam d) = N₂ (Fintype.card σ + 1) d := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ := (div_lt_iff₀ (by linarith : (0:ℝ) < d)).mp hl
  have h₃ : 0 ≤ lam := (div_nonneg (by linarith) (Nat.cast_nonneg _)).trans hl.le
  rw [← (weightedEquiv σ h₃ hu h₂.le).finrank_eq, finrank_allowed σ hd]

end KahlerRigidity

