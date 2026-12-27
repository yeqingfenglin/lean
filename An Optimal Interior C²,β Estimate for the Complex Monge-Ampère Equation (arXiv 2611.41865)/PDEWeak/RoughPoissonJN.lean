import DifferentialGeometry.External.DeGiorgi.Oscillation.LocalJohnNirenberg
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import PshLines.FirstPass.ComplexManifold
import KEBall.BedfordTaylorCoordinates

/-!
# Local finite moments from bounded mean oscillation

Use the distribution function estimate on a real ball. Integration
against the layer cake weight gives all finite moments. The coordinate
isometry preserves the full family of subballs, their means and volume.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Filter MeasureTheory Metric Set
open scoped ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughPoisson

private theorem memLp_of_tail {E : Type} [MeasurableSpace E] {μ : Measure E}
    {g : E → ℝ} (hg : Measurable g) {A : ℝ≥0∞} (hA : A < ∞) {b : ℝ} (hb : 0 < b)
    (htail : ∀ t : ℝ, 0 < t → μ {x | t < ‖g x‖} ≤ A * ENNReal.ofReal (Real.exp (-t/b)))
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) : MemLp g p μ := by
  have hp₀ := zero_lt_one.trans_le hp
  have hq := ENNReal.toReal_pos hp₀.ne' hp'
  let k (t : ℝ) := t ^ (p.toReal - 1) * Real.exp (-b⁻¹ * t)
  have hk : IntegrableOn k (Ioi 0) := by
    simpa only [k, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < p.toReal - 1)
        (zero_lt_one : (0:ℝ) < 1) (inv_pos.mpr hb)
  have hk' : (∫⁻ t in Ioi 0, ENNReal.ofReal (k t)) < ∞ := by
    apply (hasFiniteIntegral_iff_ofReal _).mp hk.2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := mem_Ioi.mp ht
    exact mul_nonneg (Real.rpow_nonneg ht'.le _) (Real.exp_pos _).le
  rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable hp₀.ne' hp']
  refine ⟨(hg.norm.pow_const _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
    Real.rpow_nonneg (norm_nonneg (g x)) _)]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun x => norm_nonneg (g x)) hg.norm.aemeasurable hq]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hA hk')
  rw [← lintegral_const_mul' A _ hA.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine (mul_le_mul_left (htail t (mem_Ioi.mp ht)) _).trans_eq ?_
  unfold k
  rw [mul_assoc,mul_comm (ENNReal.ofReal (Real.exp _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (mem_Ioi.mp ht).le _)]
  rw [div_eq_inv_mul,neg_mul,mul_neg]

private theorem real_moments {d : ℕ} {o : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hR : 0 < R) (hM : 0 < M)
    (hF : Measurable F) (hi : IntegrableOn F (ball o (6 * R)) volume)
    (hB : ∀ z, ∀ s : ℝ, 0 < s → closedBall z s ⊆ ball o (6 * R) →
      (⨍ x in ball z s, ‖F x - ⨍ y in ball z s, F y‖) ≤ M)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    MemLp F p (volume.restrict (ball o R)) := by
  let a := ⨍ x in ball o R, F x
  let μ := volume.restrict (ball o R)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hg : MemLp (fun x => F x - a) p μ := by
    refine memLp_of_tail (hF.sub measurable_const)
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := DeGiorgi.CJN d))
        (measure_ball_lt_top (x := o) (r := R) (μ := volume)))
      (mul_pos (DeGiorgi.C_JN_pos d) hM) ?_ p hp hp'
    intro t ht
    unfold μ
    rw [Measure.restrict_apply' measurableSet_ball,inter_comm]
    exact DeGiorgi.john_nirenberg_local hR hM hF hi hB ht
  have hc : MemLp (fun _ => a) p μ := memLp_const _
  exact (hg.add hc).ae_eq (Eventually.of_forall fun x => sub_add_cancel (F x) a)

open KEBall
variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem measurable_moments {o : X} {R M : ℝ} {F : X → ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hF : Measurable F) (hi : IntegrableOn F (ball o (6 * R)) volume)
    (hB : ∀ z : X, ∀ s : ℝ, 0 < s → closedBall z s ⊆ ball o (6 * R) →
      (⨍ x in ball z s, ‖F x - ⨍ y in ball z s, F y‖) ≤ M)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    MemLp F p (volume.restrict (ball o R)) := by
  let e := complexCoordinates n
  have hm : MeasurePreserving e volume volume := complexCoordinates_measurePreserving n
  have hem : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre (x : X) (s : ℝ) : e ⁻¹' ball x s = ball (e.symm x) s := by
    ext z
    rw [mem_preimage,mem_ball,mem_ball,← e.isometry.dist_eq z (e.symm x),e.apply_symm_apply]
  have hav (g : X → ℝ) (z : E n) (s : ℝ) :
      (⨍ x in ball z s, g (e x)) = ⨍ x in ball (e z) s, g x := by
    have he := hpre (e z) s
    rw [e.symm_apply_apply] at he
    have hb := hm.measure_preimage (s := ball (e z) s) measurableSet_ball.nullMeasurableSet
    rw [← he,setAverage_eq,setAverage_eq,measureReal_def,measureReal_def,hb]
    congr 1
    exact hm.setIntegral_preimage_emb hem g _
  rw [← (hm.restrict_preimage_emb hem (ball o R)).map_eq,hem.memLp_map_measure_iff,hpre]
  apply real_moments hR hM (hF.comp hm.measurable) _ _ p hp hp'
  · rw [← hpre]
    exact (hm.integrableOn_comp_preimage hem).mpr hi
  · intro z s hs hsub
    have hsub' : closedBall (e z) s ⊆ ball o (6 * R) := by
      rw [← e.image_closedBall,image_subset_iff,hpre]
      exact hsub
    simp only [Function.comp_apply,hav F]
    exact (hav (fun x => ‖F x - ⨍ y in ball (e z) s, F y‖) z s).trans_le
      (hB (e z) s hs hsub')

/-- Local bounded mean oscillation implies every finite Lebesgue moment.
The function itself need only be locally integrable, as the hypotheses
and the conclusion are unchanged upon replacement almost everywhere. -/
theorem moments [NeZero n] {o : X} {R M : ℝ} {F : X → ℝ}
    (hR : 0 < R) (hM : 0 < M) (hF : LocallyIntegrable F volume)
    (hB : ∀ z : X, ∀ s : ℝ, 0 < s → closedBall z s ⊆ ball o (6 * R) →
      (⨍ x in ball z s, ‖F x - ⨍ y in ball z s, F y‖) ≤ M)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    MemLp F p (volume.restrict (ball o R)) := by
  let G := hF.aestronglyMeasurable.mk F
  have hG : Measurable G := hF.aestronglyMeasurable.measurable_mk
  have he : F =ᵐ[volume] G := hF.aestronglyMeasurable.ae_eq_mk
  have hi : IntegrableOn F (ball o (6 * R)) volume :=
    (hF.integrableOn_isCompact (isCompact_closedBall o _)).mono_set ball_subset_closedBall
  rw [memLp_congr_ae (ae_restrict_of_ae he)]
  refine measurable_moments hR hM hG (Integrable.congr hi (ae_restrict_of_ae he)) ?_ p hp hp'
  intro z s hs hsub
  have hav : (⨍ x in ball z s, G x) = ⨍ x in ball z s, F x :=
    setAverage_congr_fun measurableSet_ball (he.mono fun _ hx _ => hx.symm)
  rw [hav]
  refine le_trans (le_of_eq ?_) (hB z s hs hsub)
  apply setAverage_congr_fun measurableSet_ball
  filter_upwards [he] with x hx _
  rw [hx]

end PDEWeak.RoughPoisson
