import CheegerColding.TimeCost
import PoincareLib.Geometry.Riemannian.Measure.Green.Lipschitz

/-!
# Selecting an auxiliary endpoint for a family of segments

A measurable infinite penalty on a null set ensures radial differentiability
and unique interpolation whenever the selected cost is finite.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric
open scoped ENNReal

section Measure

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

theorem null_penalty {P : Z → Prop} (h : ∀ᵐ z ∂μ, P z)
    {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∃ F : Z → ℝ≥0∞, Measurable F ∧ (∀ z, f z ≤ F z) ∧ (∀ z, F z ≠ ⊤ → P z) ∧
      (∫⁻ z, F z ∂μ) = ∫⁻ z, f z ∂μ := by
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let F := N.indicator (fun _ => (⊤ : ℝ≥0∞)) + f
  refine ⟨F,(measurable_const.indicator hNm).add hf,
    fun _ => le_add_self,fun z hz => ?_,lintegral_congr_ae ?_⟩
  · by_contra h
    exact hz (by simp [F,indicator_of_mem (hN h)])
  · filter_upwards [compl_mem_ae_iff.mpr hN0] with z hz
    simp [F,indicator_of_notMem (show z ∉ N from hz)]

theorem select_first_of_double_lt {F : Z → Z → ℝ≥0∞} {A B : Set Z}
    (hA : MeasurableSet A) {ε : ℝ≥0∞}
    (h : (∫⁻ x in A, ∫⁻ y in B, F x y ∂μ ∂μ) < μ A * μ B * ε) :
    ∃ x ∈ A, (∫⁻ y in B, F x y ∂μ) < ε * μ B := by
  by_contra! hn
  apply h.not_ge
  calc
    _ = ∫⁻ _ in A, ε * μ B ∂μ := by rw [setLIntegral_const]; ac_rfl
    _ ≤ _ := setLIntegral_mono' hA hn

end Measure

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

/-- Good radial behavior is attached to the auxiliary endpoint y.
No jointly measurable choice of minimizing segments is required. -/
def RegularRay (g : RiemannianMetric (m+1) X) (y z : X) : Prop :=
  UniqueInterpolation y z ∧
    MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun x => (g.edist y x).toReal) z

theorem exists_radial_cost (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {o y : X} {R : ℝ} (hR : 0 < R) (hy : y ∈ ball o R)
    {f : X → ℝ≥0∞} (hf : Continuous f) :
    ∃ F : X → ℝ≥0∞, Measurable F ∧ (∀ z, f z ≤ F z) ∧ (∀ z, timeCost f y z ≤ F z) ∧
      (∀ z, F z ≠ ⊤ → RegularRay g y z) ∧
      (∫⁻ z in ball o (3*R), F z ∂g.volumeMeasure) =
        (∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure) +
        ∫⁻ z in ball o (3*R), timeCost f y z ∂g.volumeMeasure := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hsub : ball o (3*R) ⊆ ball y (4*R) := ball_subset_ball' (by
    linarith [mem_ball.mp hy,dist_comm o y])
  have hgood : ∀ᵐ z ∂g.volumeMeasure.restrict (ball o (3*R)), RegularRay g y z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_unique_segment g (by omega) hc hd y _ (by positivity)),
      ae_restrict_of_ae (g.ae_mDifferentiableAt_distance y)] with z h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨F,hF,hf',hreg,hi⟩ := null_penalty hgood (hf.measurable.add (measurable_timeCost hf y))
  refine ⟨F,hF,fun z => le_self_add.trans (hf' z),fun z => le_add_self.trans (hf' z),
    hreg,hi.trans ?_⟩
  exact lintegral_add_left hf.measurable _

theorem endpoint_volume_ratio (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o x : X} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hx : x ∈ closedBall o R) :
    g.volumeMeasure (ball o (3*R)) ≤ ENNReal.ofReal (growthConstant (m+1) 1 (4*R) ρ) *
      g.volumeMeasure (ball x ρ) := by
  have hR := hρ.trans_le hρR
  have hs : ball o (3*R) ⊆ ball x (4*R) :=
    ball_subset_ball' (by linarith only [mem_closedBall.mp hx,dist_comm o x])
  refine ((measure_mono hs).trans (volume_growth D (by omega) hc hd hk hρ
    (by linarith : ρ ≤ 4*R) (by
      intro z _
      simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul] using hRic z))).trans ?_
  unfold growthConstant
  gcongr

end CheegerColding
