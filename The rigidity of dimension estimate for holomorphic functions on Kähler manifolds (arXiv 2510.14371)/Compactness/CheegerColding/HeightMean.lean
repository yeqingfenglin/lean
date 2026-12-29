import CheegerColding.HeightPolarization
import CheegerColding.MeanBound
import CheegerColding.ApproximateFrame

/-!
# Average Gram and Hessian bounds from harmonic heights

The integral of each individual error suffices. No correlation hypothesis
on errors in different directions is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o : X} {δ k c b : ℝ} {u v w f h j : X → ℝ}

def polarizationCost (m : ℕ) : ℝ := 4*(harmonicLip m)^2 + 8

section
variable [ProperSpace X]

omit [ConnectedSpace X] in
theorem UnitHeight.error_mean (hu : UnitHeight D o δ f u) :
    MeanBound g.volumeMeasure (ball o 5) (splittingError D u) (δ^2) :=
  ⟨integrable_ball_of_continuous (continuous_splittingError D hu.smooth) _ _,hu.error⟩

omit [ConnectedSpace X] in
theorem UnitHeight.hessian_mean (hu : UnitHeight D o δ f u) :
    MeanBound g.volumeMeasure (ball o 5) (hessianSq D u) (δ^2) := by
  have hc : Continuous (hessianSq D u) := (D.contMDiff_hessian_normSq hu.smooth).continuous
  exact hu.error_mean.mono measurableSet_ball (integrable_ball_of_continuous hc _ _)
    (fun _ _ => le_add_of_nonneg_left (sq_nonneg _))

omit [ConnectedSpace X] in
theorem UnitHeight.defect_mean (hu : UnitHeight D o δ f u) (hδ : 0 < δ) :
    MeanBound g.volumeMeasure (ball o 5) (fun x => |energy D u x - 1|) (2*δ) := by
  have hi : IntegrableOn (fun x => |energy D u x - 1|) (ball o 5) g.volumeMeasure :=
    integrable_ball_of_continuous ((smooth_energy D hu.smooth).continuous.sub continuous_const).abs _ _
  have h := (MeanBound.const (μ := g.volumeMeasure) (S := ball o 5) measure_ball_lt_top.ne δ).add
    (hu.error_mean.mul (by positivity : 0 ≤ δ⁻¹))
  apply (h.mono measurableSet_ball hi _).weaken
  · field_simp
    linarith
  intro x _
  rw [← Real.sqrt_sq_eq_abs,← div_eq_inv_mul]
  exact sqrt_le_linear hδ (sq_nonneg _) (le_add_of_nonneg_right (hessianSq_nonneg _ _ _))

theorem UnitHeight.pair_mean (hu : UnitHeight D o δ f u) (hv : UnitHeight D o δ h v)
    (hw : UnitHeight D o δ j w) (hm : 0 < m)
    (hcomp : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hc' : c ≤ 2) (hc₂ : c^2 = 2 + 2*b)
    (he : ∀ x, c*j x = f x + h x) :
    MeanBound g.volumeMeasure (ball o 5)
      (fun x => |g.inner x (D.gradient u x) (D.gradient v x) - b|) (polarizationCost m * δ) := by
  have hi : IntegrableOn (fun x => |g.inner x (D.gradient u x) (D.gradient v x) - b|)
      (ball o 5) g.volumeMeasure := integrable_ball_of_continuous
    ((continuous_gradient_pair D hu.smooth hv.smooth).sub continuous_const).abs _ _
  have ha := MeanBound.const (μ := g.volumeMeasure) (S := ball o 5) measure_ball_lt_top.ne
    (4*(harmonicLip m)^2*δ)
  have hb := ((ha.add (hu.defect_mean hδ)).add (hv.defect_mean hδ)).add
    ((hw.defect_mean hδ).mul (by norm_num : (0:ℝ) ≤ 2))
  exact (hb.mono measurableSet_ball hi (fun x hx =>
    hu.gram_pair hv hw hm hcomp hd hk hk' hRic hδ hc hc' hc₂ he hx)).weaken
    (le_of_eq (by unfold polarizationCost; ring))

end

theorem choose_direction_tolerance (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ((m+1:ℕ):ℝ) * (((m+1:ℕ):ℝ) * (polarizationCost m * δ)) ≤ η ∧
      ((m+1:ℕ):ℝ) * δ^2 ≤ η := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let n := ((m+1:ℕ):ℝ)
  have hh := ((ht.const_mul (polarizationCost m)).const_mul n).const_mul n
  have ha := (ht.pow 2).const_mul n
  simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh ha
  obtain ⟨δ,hδ,h₁,h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hh.eventually (gt_mem_nhds hη)).and (ha.eventually (gt_mem_nhds hη)))).exists
  exact ⟨δ,hδ,h₁.le,h₂.le⟩

end CheegerColding
