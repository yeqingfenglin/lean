import CheegerColding.MixedHessian
import CheegerColding.HeightMean
import CheegerColding.SegmentPoincare
import CheegerColding.AuxiliaryChoice
import KahlerRigidity.LiuPluriharmonic

/-!
# Oscillation of the rotated Gram matrix

Parallelism of the complex structure allows the pointwise derivative
bound to use just the Hessians of the two harmonic coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {x p : X} {u v f h : X → ℝ} {δ : ℝ}

local notation "Iᵣ" => 𝓡 (m+1)


/-- One entry of the rotated Gram matrix. -/
def rotation (u v : X → ℝ) (x : X) : ℝ :=
  g.inner x (K.J x (D.gradient u x)) (D.gradient v x)

theorem smooth_rotation (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hv : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ v) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (rotation K u v) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  intro y
  exact (K.smooth _ y (D.contMDiffAt_gradient (hu y))).inner_bundle
    (D.contMDiffAt_gradient (hv y))

theorem rotated_norm (x : X) (v : TangentSpace Iᵣ x) :
    g.tangentNorm x (K.J x v) = g.tangentNorm x v :=
  congrArg Real.sqrt (K.isometry x v v)

theorem rotation_derivative (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hv : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ v)
    (x : X) (w : ∀ y : X, TangentSpace Iᵣ y) :
    mvfderiv Iᵣ (rotation K u v) x (w x) =
      D.hessian v x (w x) (K.J x (D.gradient u x)) -
      D.hessian u x (w x) (K.J x (D.gradient v x)) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hgu := D.contMDiffAt_gradient (hu x)
  have ha := D.metricCompatible.mvfderiv_inner_eq w
    ((K.smooth _ x hgu).mdifferentiableAt (by simp))
    ((D.contMDiffAt_gradient (hv x)).mdifferentiableAt (by simp))
  refine ha.trans ?_
  change g.inner x (D.connection (fun y => K.J y (D.gradient u y)) x (w x)) (D.gradient v x) +
    g.inner x (K.J x (D.gradient u x)) (D.connection (D.gradient v) x (w x)) = _
  rw [D.hessian_eq_inner_connection_gradient (hu x),D.hessian_eq_inner_connection_gradient (hv x),
    K.parallel _ x hgu,K.skew,g.symm x (D.connection (D.gradient v) x (w x))]
  ring

theorem rotation_energy_le (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hv : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ v)
    {L : ℝ} (hL : 0 ≤ L)
    (h₁ : g.tangentNorm x (D.gradient u x) ≤ L)
    (h₂ : g.tangentNorm x (D.gradient v x) ≤ L) :
    g.tangentNorm x (D.gradient (rotation K u v) x)^2 ≤
      2*L^2*(hessianSq D u x + hessianSq D v x) := by
  let w := D.gradient (rotation K u v)
  let t := g.tangentNorm x (w x)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have h₃ : t^2 ≤ (Real.sqrt (hessianSq D v x) + Real.sqrt (hessianSq D u x))*L*t := by
    have he : t^2 = mvfderiv Iᵣ (rotation K u v) x (w x) := by
      rw [← D.inner_gradient]
      exact gradNorm_sq D _ _
    rw [he,rotation_derivative K hu hv x w]
    apply (le_abs_self _).trans
    apply (abs_sub _ _).trans
    apply (add_le_add (mixed_hessian_bound D hv _ _) (mixed_hessian_bound D hu _ _)).trans
    rw [rotated_norm,rotated_norm]
    change Real.sqrt _ * t * _ + Real.sqrt _ * t * _ ≤ _
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq (by ring)
  have hm : t ≤ (Real.sqrt (hessianSq D v x) + Real.sqrt (hessianSq D u x))*L := by
    rcases ht.eq_or_lt with h|h
    · rw [← h]
      positivity
    exact le_of_mul_le_mul_right (by simpa only [sq] using h₃) h
  apply (pow_le_pow_left₀ ht hm 2).trans
  rw [mul_pow,mul_comm _ (L^2),mul_assoc]
  have hs := sq_nonneg (Real.sqrt (hessianSq D v x) - Real.sqrt (hessianSq D u x))
  have hv' := Real.sq_sqrt (hessianSq_nonneg D v x)
  have hu' := Real.sq_sqrt (hessianSq_nonneg D u x)
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

def rotationCost (m : ℕ) (δ : ℝ) : ℝ :=
  2^2 * (segmentConstant (m+1) 0 1).toReal * (2*(harmonicLip m)^2 * (δ^2 + δ^2))

theorem rotationCost_nonneg (m : ℕ) (δ : ℝ) : 0 ≤ rotationCost m δ := by
  unfold rotationCost
  positivity

theorem rotationCost_zero (m : ℕ) : rotationCost m 0 = 0 := by simp [rotationCost]

variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

/-- The average oscillation estimate keeps the volume factors, allowing
the sequence to collapse. -/
theorem rotation_oscillation (hc : MetricComplete g)
    (hd : ∀ y z, dist y z = (g.edist y z).toReal)
    (hr : ∀ y w, 0 ≤ D.ricci y w w)
    (hu : UnitHeight D p δ f u) (hv : UnitHeight D p δ h v) :
    (∫⁻ y in ball p 1, ∫⁻ z in ball p 1,
      ENNReal.ofReal |rotation K u v y - rotation K u v z|^2 ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      ENNReal.ofReal (rotationCost m δ) * g.volumeMeasure (ball p 5) *
        g.volumeMeasure (ball p 1) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let μ := g.volumeMeasure
  let L := harmonicLip m
  let F := rotation K u v
  have hi := poincare_pair_sq D (by omega) hc hd (le_refl (0:ℝ))
    (o := p) (by norm_num : (0:ℝ) < 1)
    (by intro y _ w; simpa using hr y w) (smooth_rotation K hu.smooth hv.smooth)
  have hb := (hu.hessian_mean.add hv.hessian_mean).mul (by positivity : 0 ≤ 2 * L^2)
  have ht := hb.lintegral measure_ball_lt_top.ne
    (Eventually.of_forall fun y => mul_nonneg (by positivity) (add_nonneg
      (hessianSq_nonneg D u y) (hessianSq_nonneg D v y))) (by positivity)
  have he : (∫⁻ z in ball p (3*1), ENNReal.ofReal (g.tangentNorm z (g.gradient F z))^2 ∂μ) ≤
      ENNReal.ofReal (2*L^2*(δ^2+δ^2)) * μ (ball p 5) := by
    apply le_trans _ ht
    apply le_trans _ (lintegral_mono_set (ball_subset_ball (by norm_num : (3:ℝ)*1 ≤ 5)))
    apply setLIntegral_mono' measurableSet_ball
    intro z hz
    have hs : z ∈ ball p 10 := ball_subset_ball (by norm_num : (3:ℝ)*1 ≤ 10) hz
    rw [← ENNReal.ofReal_pow (show 0 ≤ g.tangentNorm z (g.gradient F z) from Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (rotation_energy_le K hu.smooth hv.smooth (harmonicLip_pos m).le
      (hu.lip z hs) (hv.lip z hs))
  apply hi.trans
  apply (mul_le_mul_right (mul_le_mul_right he _) _).trans
  have hcost : ENNReal.ofReal (rotationCost m δ) =
      ENNReal.ofReal 2^2 * segmentConstant (m+1) 0 1 *
        ENNReal.ofReal (2*L^2*(δ^2+δ^2)) := by
    unfold rotationCost
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (segmentConstant_ne_top _ _ _),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  rw [hcost,mul_one]
  dsimp only [L, μ]
  exact le_of_eq (by ring)

end KahlerRigidity.CheegerColding.MixedLimit
