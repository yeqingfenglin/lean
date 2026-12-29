import CheegerColding.CenterFrame

/-!
# Quantitative conditions for an approximate harmonic frame

Here both errors are absolute integrals divided by the volume of
the working ball. Neither orthogonality at a prescribed point nor
a lower bound on that volume is required.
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
  {D : LeviCivitaData g} {o : X} {L δ τ η : ℝ} {u : Fin (m+1) → X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem continuous_gradient_pair (D : LeviCivitaData g) {v w : X → ℝ}
    (hv : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ v) (hw : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ w) :
    Continuous (fun x => g.inner x (D.gradient v x) (D.gradient w x)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((D.contMDiffAt_gradient (hv x)).inner_bundle
    (D.contMDiffAt_gradient (hw x))).continuousAt

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem continuous_coordinateGram (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) :
    Continuous (coordinateGram D u) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    ((continuous_gradient_pair D (hu i) (hu j)).sub continuous_const).abs

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem coordinateGram_nonneg (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ) (x : X) :
    0 ≤ coordinateGram D u x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

def totalHessian (D : LeviCivitaData g) (u : Fin (m+1) → X → ℝ) (x : X) : ℝ :=
  ∑ i, hessianSq D (u i) x

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem continuous_totalHessian (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) :
    Continuous (totalHessian D u) :=
  continuous_finsetSum _ fun i _ => (D.contMDiff_hessian_normSq (hu i)).continuous

structure ApproximateFrame (D : LeviCivitaData g) (o : X) (L η : ℝ)
    (u : Fin (m+1) → X → ℝ) : Prop where
  smooth : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)
  compact : ∀ i, HasCompactSupport (u i)
  harmonic : ∀ i, ∀ y ∈ ball o 5, D.laplacian (u i) y = 0
  lip : ∀ i, ∀ y ∈ ball o 5, g.tangentNorm y (D.gradient (u i) y) ≤ L
  gram : (∫ y in ball o 5, coordinateGram D u y ∂g.volumeMeasure) ≤
    η * g.volumeMeasure.real (ball o 5)
  hess : (∫ y in ball o 5, totalHessian D u y ∂g.volumeMeasure) ≤
    η * g.volumeMeasure.real (ball o 5)

theorem choose_frame_tolerance (m : ℕ) (L : ℝ) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ τ ∧ τ/2 + (((m+1:ℕ):ℝ)*(2*L)^2) * η / (τ/2) ≤ τ := by
  let A := ((m+1:ℕ):ℝ)*(2*L)^2
  have ht : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := (((ht.const_mul A).div_const (τ/2)).const_add (τ/2))
  rw [mul_zero,zero_div,add_zero] at hh
  obtain ⟨η,hη,ha,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((ht.eventually (gt_mem_nhds hτ)).and
      (hh.eventually (gt_mem_nhds (half_lt_self hτ))))).exists
  exact ⟨η,hη,ha.le,hb.le⟩

omit [ConnectedSpace X] in
theorem ApproximateFrame.bound [ProperSpace X] (F : ApproximateFrame D o L η u)
    (hδ : 0 < δ) (hη : δ + (((m+1:ℕ):ℝ)*(2*L)^2) * η / δ ≤ τ) :
    (∫ y in ball o 5, frameHess D u L δ y ∂g.volumeMeasure) ≤
      τ * g.volumeMeasure.real (ball o 5) := by
  let A := ((m+1:ℕ):ℝ)*(2*L)^2
  have hA : 0 ≤ A := by unfold A; positivity
  let μ := g.volumeMeasure
  let U := ball o 5
  have hi : IntegrableOn (totalHessian D u) U μ :=
    ((continuous_totalHessian D F.smooth).continuousOn.integrableOn_compact
      (isCompact_closedBall o 5)).mono_set ball_subset_closedBall
  have hb : IntegrableOn (fun _ => δ) U μ := integrableOn_const measure_ball_lt_top.ne
  have hh : IntegrableOn (fun y => A * totalHessian D u y / δ) U μ :=
    (hi.const_mul _).div_const _
  change (∫ y in U, δ + A * totalHessian D u y / δ ∂μ) ≤ τ * μ.real U
  rw [integral_add hb hh,integral_div,integral_const_mul,setIntegral_const,smul_eq_mul]
  calc
    _ ≤ μ.real U * δ + A * (η * μ.real U) / δ :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left F.hess hA) hδ.le)
    _ = (δ + A * η / δ) * μ.real U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hη measureReal_nonneg

end CheegerColding
