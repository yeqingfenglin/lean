import PDEWeak.RoughPoissonEntry
import PDEWeak.RoughPoissonMean
import PDEWeak.RoughPoissonEnergy

/-!
# The interior Poisson estimate for bounded data

Starting from a bounded distributional Laplacian, construct each real
second derivative as a distribution represented by a function. Apply the
local harmonic decomposition and the John–Nirenberg estimate on smaller
balls. This argument uses no assumption on real second derivatives or
on the Monge–Ampère measure.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Metric Set Filter Laplacian
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} [NeZero n] {o z : ComplexModel n} {u F w : ComplexModel n → ℝ}
  {R r B : ℝ} {a b : ComplexModel n}
local notation "X" => ComplexModel n

omit [NeZero n] in
theorem split_entry (hF : LocallyIntegrable F volume) (hE : Entry o r u a b F)
    (hr : r ≤ R) (hB : 0 ≤ B) (hw : MemLp w ∞ (volume.restrict (ball o R)))
    (hb : ∀ᵐ y ∂volume.restrict (ball o R), |w y| ≤ B)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ 2 ψ → Function.support ψ ⊆ ball o R →
      (∫ y, u y * Δ ψ y) = ∫ y in ball o R, ψ y * w y)
    (x : X) (t : ℝ) (hi : ball x (12*t) ⊆ ball o r) :
    Decomposition x (6*t) F (B * ‖a‖ * ‖b‖) := by
  intro z hz s hs hs'
  have hsub : ball z (2*s) ⊆ ball o r :=
    (ball_subset_ball' (by linarith [mem_ball.mp hz] : 2*s + dist z x ≤ 12*t)).trans hi
  have hi' := hsub.trans (ball_subset_ball hr)
  have hm := Measure.restrict_mono (μ := volume) hi' le_rfl
  obtain ⟨V,hV,hbound,hv⟩ := defect (by positivity : 0 < 2*s) hB
    (hw.mono_measure hm) (ae_mono hm hb) a b
  change PoissonEntry z (2*s) w a b V at hv
  have hV' := hV.locallyIntegrable (by norm_num)
  refine ⟨V,hV',hbound,harmonic_mean hs (hF.sub hV') ?_⟩
  intro ψ hψ ht
  have hc : HasCompactSupport (Δ ψ) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall z (2*s)) ((subset_tsupport _).trans
      ((support_lap ψ).trans (ht.trans ball_subset_closedBall)))
  have hd := smooth_lap hψ
  have hFi : Integrable (fun y => F y * Δ ψ y) volume :=
    hF.integrable_smul_right_of_hasCompactSupport hd.continuous hc
  have hVi : Integrable (fun y => V y * Δ ψ y) volume :=
    hV'.integrable_smul_right_of_hasCompactSupport hd.continuous hc
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub hFi hVi,hv ψ hψ ht,hE _ hd ((support_lap ψ).trans (ht.trans hsub)),
    restrict_identity h hi' a b hψ ht,sub_self]

/-- The same representative of the distributional Hessian belongs to
every finite Lᵖ on the prescribed inner ball. -/
theorem interior_entry (hu : Continuous u) (hB : 0 ≤ B)
    (hΔ : LaplacianDensity o R u B) (hr : 0 < r) (hlt : r < R) (a b : X) :
    ∃ F : X → ℝ, Entry o r u a b F ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → MemLp F p (volume.restrict (ball o r)) := by
  obtain ⟨w,hw,hb,h⟩ := hΔ
  have hb' : ∀ᵐ y ∂volume.restrict (ball o R), |w y| ≤ B := by
    filter_upwards [hb] with y hy using (abs_of_nonneg hy.1).trans_le hy.2
  obtain ⟨V,hV,_,hv⟩ := defect (hr.trans hlt) hB hw hb' a b
  obtain ⟨s,hs,hs'⟩ := exists_between hlt
  obtain ⟨F,hF,hE⟩ := weak_entry (o := o) (R := R) (a := a) (b := b)
    (hr.trans hs) hs' hu hV (fun ψ hψ ht =>
      (hv ψ hψ ht).trans (restrict_identity h subset_rfl a b hψ ht).symm)
  refine ⟨F,fun ψ hψ ht => hE ψ hψ (ht.trans (ball_subset_ball hs.le)),?_⟩
  exact entry_moments hF hs (fun x t _ =>
    split_entry hF hE hs'.le hB hw hb' h x t)

end PDEWeak.RoughPoisson
