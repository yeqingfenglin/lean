import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# De Giorgi iteration for the weighted superlevel sets of Section 3

All measures are allowed to be infinite outside the open set. The last
step uses full support only inside that set.
-/

open Filter MeasureTheory Set
open scoped Topology
namespace HessianEstimates

/-- The extinction time in the De Giorgi lemma, with no continuity assumption
on the decreasing function. We use a positive iteration constant. -/
theorem de_giorgi {φ : ℝ → ℝ} {s₀ C δ : ℝ} (hc : 0 < C) (hd : 0 < δ)
    (hn : ∀ s ≥ s₀, 0 ≤ φ s) (hm : AntitoneOn φ (Ici s₀))
    (h : ∀ s ≥ s₀, ∀ t > 0, t * φ (s+t) ≤ C * φ s ^ (1+δ))
    {s : ℝ} (hs : 2*C*(φ s₀)^δ / (1 - (2:ℝ)^(-δ)) + s₀ ≤ s) :
    φ s = 0 := by
  let r := ((1:ℝ)/2)^δ
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have hpr : 0 < r := by unfold r; positivity
  have hr' : (2:ℝ)^(-δ) = r := by
    unfold r
    rw [one_div, Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
  let L := 2*C*(φ s₀)^δ / (1 - r)
  have h0 := hn s₀ le_rfl
  have hden : 0 < 1 - r := sub_pos.mpr hr
  have hL : 0 ≤ L := by unfold L; positivity
  rw [hr'] at hs
  change L + s₀ ≤ s at hs
  have hs0 : s₀ ≤ s := by linarith
  have hC := hc.le
  rcases h0.eq_or_lt with hz | hpos
  · exact le_antisymm ((hm (mem_Ici.mpr le_rfl) hs0 hs0).trans hz.ge) (hn _ hs0)
  let x (j : ℕ) := L*(1-r^j)+s₀
  let y (j : ℕ) := φ s₀ * ((1:ℝ)/2)^j
  have hx (j : ℕ) : s₀ ≤ x j := by
    exact le_add_of_nonneg_left (mul_nonneg hL (sub_nonneg.mpr
      (pow_le_one₀ hpr.le hr.le)))
  have hy (j : ℕ) : 0 < y j := by unfold y; positivity
  have step (j : ℕ) : x (j+1) = x j + 2*C*y j^δ := by
    have hp : y j^δ = φ s₀^δ * r^j := by
      unfold y r
      rw [Real.mul_rpow h0 (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num)]
    have hmul : L * (1-r) = 2*C*φ s₀^δ := div_mul_cancel₀ _ hden.ne'
    unfold x
    rw [hp, pow_succ]
    linear_combination r^j * hmul
  have bound (j : ℕ) : φ (x j) ≤ y j := by
    induction j with
    | zero => simp [x,y]
    | succ j ih =>
      have hp : 0 < 2*C*y j^δ := by have := hy j; positivity
      rw [step]
      apply le_of_mul_le_mul_left _ hp
      refine (h _ (hx j) _ hp).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hn _ (hx j)) ih (by linarith : 0 ≤ 1+δ)) hC).trans ?_
      rw [Real.rpow_add (hy j), Real.rpow_one, show y (j+1) = y j * (1/2) by
        unfold y; rw [pow_succ, mul_assoc]]
      exact le_of_eq (by ring)
  have lim : Tendsto y atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (φ s₀)
  refine le_antisymm (ge_of_tendsto' lim fun j => ?_) (hn _ hs0)
  have hj : x j ≤ s := by
    refine le_trans ?_ hs
    unfold x
    exact add_le_add_left (mul_le_of_le_one_right hL (sub_le_self _ (by positivity))) _
  exact (hm (hx j) hs0 hj).trans (bound j)

/-- The auxiliary estimate with a factor of A^(1/(k+1)) implies the
superlinear estimate used in the iteration. -/
theorem absorb_moment {a b D k p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hk : 0 < k) (hp : k + 1 < p)
    (h : a ≤ a ^ (1/(k+1)) * (D * b ^ (1 - 1/p))) :
    a ≤ D ^ ((k+1)/k) * b ^ ((1 - 1/p) * ((k+1)/k)) := by
  have hp' : 0 < p := by linarith
  have hk' : 0 < k+1 := by linarith
  rcases ha.eq_or_lt with hz | ha'
  · rw [← hz]
    positivity
  have h1 : a ^ (k/(k+1)) ≤ D * b ^ (1 - 1/p) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha' (1/(k+1)))
    rw [← Real.rpow_add ha', show 1/(k+1)+k/(k+1) = 1 by field_simp; ring,
      Real.rpow_one]
    exact h
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (k+1)/k)
  rw [Real.mul_rpow hD (by positivity), ← Real.rpow_mul ha,
    show k/(k+1)*((k+1)/k) = 1 by field_simp, Real.rpow_one, ← Real.rpow_mul hb] at h2
  exact h2

/-- Weighted superlevel sets. The density F in Section 3 is included in μ. -/
def above {X : Type*} (U : Set X) (w : X → ℝ) (s : ℝ) : Set X := U ∩ w ⁻¹' Ioi s

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {U : Set X} {w : X → ℝ}

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma above_mono {a b : ℝ} (h : a ≤ b) :
    above U w b ⊆ above U w a := fun _ hx => ⟨hx.1, h.trans_lt hx.2⟩

/-- The estimate t φ(s+t) ≤ A(s) for a finite weighted measure on U. -/
theorem level_mass_le (hU : IsOpen U) (hμ : μ U ≠ ⊤) (hw : ContinuousOn w U)
    {s t : ℝ} (ht : 0 < t) (hi : IntegrableOn (fun x => w x - s) (above U w s) μ) :
    t * μ.real (above U w (s+t)) ≤ ∫ x in above U w s, w x - s ∂μ := by
  have hsub : above U w (s+t) ⊆ above U w s := above_mono (by linarith)
  have hm (a : ℝ) : MeasurableSet (above U w a) :=
    (hw.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
  have hfin : μ (above U w (s+t)) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hμ
  calc
    _ = ∫ _ in above U w (s+t), t ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in above U w (s+t), w x - s ∂μ := by
        apply setIntegral_mono_on (integrableOn_const hfin) (hi.mono_set hsub) (hm _)
        intro x hx
        exact le_sub_iff_add_le'.mpr (le_of_lt hx.2)
    _ ≤ _ := by
        apply setIntegral_mono_set hi _ (Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem (hm s)] with x hx
        exact sub_nonneg.mpr (le_of_lt hx.2)

/-- Pointwise extinction of the weighted superlevel sets. -/
theorem superlevel_bound (hU : IsOpen U) (hμ : μ U ≠ ⊤)
    (hsupp : ∀ V : Set X, V ⊆ U → IsOpen V → V.Nonempty → 0 < μ V)
    (hw : ContinuousOn w U) {C δ s₀ : ℝ} (hc : 0 < C) (hd : 0 < δ)
    (hi : ∀ s ≥ s₀, IntegrableOn (fun x => w x - s) (above U w s) μ)
    (h : ∀ s ≥ s₀, (∫ x in above U w s, w x - s ∂μ) ≤ C * μ.real (above U w s) ^ (1+δ)) :
    ∀ x ∈ U, w x ≤ 2*C*μ.real (above U w s₀)^δ / (1 - (2:ℝ)^(-δ)) + s₀ := by
  let φ (a : ℝ) := μ.real (above U w a)
  have hm : AntitoneOn φ (Ici s₀) := fun _ _ _ _ hab =>
    measureReal_mono (above_mono hab) (measure_ne_top_of_subset inter_subset_left hμ)
  have hz := de_giorgi hc hd (fun _ _ => measureReal_nonneg) hm
    (fun a ha t ht => (level_mass_le hU hμ hw ht (hi a ha)).trans (h a ha)) le_rfl
  intro x hx
  by_contra! hgt
  have hp := hsupp _ inter_subset_left (hw.isOpen_inter_preimage hU isOpen_Ioi)
    ⟨x, hx, hgt⟩
  exact (ENNReal.toReal_pos hp.ne' (measure_ne_top_of_subset inter_subset_left hμ)).ne' hz

/-- Final uniform bound of Section 3, starting from the weighted moment
estimate, allowing the approximating auxiliary functions to vary with s. -/
theorem abp_iteration (hU : IsOpen U) (hμ : μ U ≠ ⊤)
    (hsupp : ∀ V : Set X, V ⊆ U → IsOpen V → V.Nonempty → 0 < μ V)
    {u ψ : X → ℝ} (hp0 : ∀ x ∈ U, 0 ≤ ψ x) (hw : ContinuousOn (u + ψ) U)
    {D k p s₀ : ℝ} (hD : 0 < D) (hk : 0 < k) (hp : k+1 < p)
    (hi : ∀ s ≥ s₀, IntegrableOn (fun x => (u + ψ) x - s) (above U (u + ψ) s) μ)
    (h : ∀ s ≥ s₀, let V := above U (u + ψ) s
                   let A := ∫ x in V, (u + ψ) x - s ∂μ
                   A ≤ A ^ (1/(k+1)) * (D * μ.real V ^ (1 - 1/p))) :
    ∀ x ∈ U, u x ≤ 2*D^((k+1)/k) * μ.real U ^ ((1 - 1/p)*((k+1)/k)-1) /
      (1 - (2:ℝ)^(-((1 - 1/p)*((k+1)/k)-1))) + s₀ := by
  let δ := (1 - 1/p)*((k+1)/k)-1
  have hp' : 0 < p := by linarith
  have hd : 0 < δ := by
    unfold δ
    field_simp
    nlinarith
  have hc := Real.rpow_pos_of_pos hD ((k+1)/k)
  have hA (s : ℝ) (hs : s₀ ≤ s) :
      (∫ x in above U (u + ψ) s, (u + ψ) x - s ∂μ) ≤
        D ^ ((k+1)/k) * μ.real (above U (u + ψ) s) ^ (1+δ) := by
    have hnonneg : 0 ≤ ∫ x in above U (u + ψ) s, (u + ψ) x - s ∂μ := by
      apply setIntegral_nonneg (hw.isOpen_inter_preimage hU isOpen_Ioi).measurableSet
      intro x hx
      exact sub_nonneg.mpr (le_of_lt hx.2)
    rw [show 1 + δ = (1 - 1/p)*((k+1)/k) by unfold δ; ring]
    exact absorb_moment hnonneg measureReal_nonneg hD.le hk hp (h s hs)
  intro x hx
  have hd' : 0 < 1 - (2:ℝ)^(-δ) := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    exact sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hd)
  refine le_trans (le_add_of_nonneg_right (hp0 x hx)) ?_
  refine (superlevel_bound hU hμ hsupp hw hc hd hi hA x hx).trans ?_
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono inter_subset_left hμ) hd.le)
    (by positivity)) hd'.le) _

end HessianEstimates
