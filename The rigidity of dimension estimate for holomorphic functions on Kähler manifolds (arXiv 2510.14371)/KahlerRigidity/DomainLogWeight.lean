import KahlerRigidity.DomainShift
import KahlerRigidity.LiuLog
import KahlerRigidity.RichbergGeometry

/-!
# The Levi form of the logarithmic boundary weight

With coefficients 6 and 2 the gradient terms cancel exactly in the
estimate for the shifted adjoint.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

open Real KahlerRigidity.Richberg

variable {η φ : X → ℝ}

theorem trace_log_boundary (hη : ContMDiff Iᵣ R ∞ η)
    {x : X} (hp : 0 < η x) (v : TangentSpace Iᵣ x) :
    K.planeTrace (fun y => -8 * log (η y)) x v -
      2 * planeEnergy K (fun y => -2 * log (η y)) x v =
        (-8 / η x) * K.planeTrace η x v := by
  have he (w : TangentSpace Iᵣ x) :
      mvfderiv Iᵣ (Real.log ∘ η) x w = (η x)⁻¹ * mvfderiv Iᵣ η x w := by
    rw [← D.inner_gradient,D.gradient_comp ((hη x).mdifferentiableAt (by simp))
      (Real.differentiableAt_log hp.ne'), Real.deriv_log,
      map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
  have hlog := hessian_log D isOpen_univ (mem_univ x) hη.contMDiffOn hp
  have hder : mvfderiv Iᵣ (fun y => -2 * log (η y)) x =
      (-2:ℝ) • mvfderiv Iᵣ (Real.log ∘ η) x := by
    ext w
    rw [mvfderiv_const_mul]
    rfl
  rw [planeTrace_scale,planeEnergy,hder]
  simp only [smul_apply, smul_eq_mul, he]
  change -8 * K.planeTrace (Real.log ∘ η) x v - _ = _
  unfold planeTrace
  field_simp
  linarith only [hlog v,hlog (K.J x v)]

theorem boundary_weight_levi (hφ : ContMDiff Iᵣ R ∞ φ) (hη : ContMDiff Iᵣ R ∞ η)
    {x : X} (hp : 0 < η x) (hs : η x ≤ 1) (v : TangentSpace Iᵣ x)
    {L : ℝ} (hL : 0 ≤ L) (h₁ : 0 ≤ K.planeTrace φ x v)
    (h₂ : K.planeTrace η x v ≤ -L * g.inner x v v) :
    L * g.inner x v v ≤
      K.planeTrace ((fun y => φ y - 6 * log (η y)) + fun y => -2 * log (η y)) x v -
        2 * planeEnergy K (fun y => -2 * log (η y)) x v := by
  have he : ((fun y => φ y - 6 * log (η y)) + fun y => -2 * log (η y)) =
      fun y => φ y + -8 * log (η y) := by
    funext y
    simp only [Pi.add_apply]
    ring
  have hh : SmoothGerm m (fun y => -8 * log (η y)) x := by
    filter_upwards [hη.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact contMDiffAt_const.mul ((Real.contDiffAt_log.mpr
      (ne_of_gt (show 0 < η y from hy))).comp_contMDiffAt (hη y))
  rw [he,K.planeTrace_add (Eventually.of_forall hφ) hh, add_sub_assoc,
    trace_log_boundary K hη hp]
  apply le_add_of_nonneg_of_le h₁
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  have hg : 0 ≤ g.inner x v v := inner_nonneg g _ _
  linarith only [h₂,mul_le_of_le_one_right (mul_nonneg hL hg) hs,mul_nonneg hL hg]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
