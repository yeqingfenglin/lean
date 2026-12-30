import Applications.ConeFrameBasic
import Applications.ConePotentialDbar
import CheegerColding.DifferenceEnergy
import CheegerColding.FrameLinear

/-!
# Energy of the affine defect of radial differentiation

For a coordinate b and a quadratic potential u, the derivative of
⟨∇u, ∇b⟩ − (b − b(q)) is the sum of Hess b applied to ∇u
and the radial Hessian defect applied to ∇b.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



open private operator_energy sum_energy from Applications.ConePotentialDbar
open GradientEstimate

omit [MeasurableSpace X] [BorelSpace X] in
theorem hessianSq_connection (D : LeviCivitaData g) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (x : X) :
    hessianSq D u x = ∑ i,
      g.inner x (D.connection (D.gradient u) x (g.orthonormalBasis x i))
        (D.connection (D.gradient u) x (g.orthonormalBasis x i)) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  unfold hessianSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [D.hessian_eq_inner_connection_gradient (hu x)]
  have h := (g.orthonormalBasis x).sum_sq_norm_inner_right
    (D.connection (D.gradient u) x (g.orthonormalBasis x i))
  simp only [Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq] at h
  simp_rw [g.symm x (D.connection (D.gradient u) x (g.orthonormalBasis x i))]
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
theorem hessianSq_apply (D : LeviCivitaData g) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (x : X) (v : T x) :
    g.inner x (D.connection (D.gradient u) x v) (D.connection (D.gradient u) x v) ≤
      g.inner x v v * hessianSq D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  rw [hessianSq_connection D hu]
  exact operator_energy _ (g.orthonormalBasis x) v

omit [MeasurableSpace X] [BorelSpace X] in
theorem hessianSq_defect (D : LeviCivitaData g) (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (x : X) :
    hessianSq D u x ≤ 2*hessianError D u x + 2*((m:ℝ)+1) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  rw [hessianSq_connection D hu]
  unfold hessianError
  dsimp only
  have he : Module.finrank ℝ (T x) = m+1 := by
    change Module.finrank ℝ E = _
    simp
  rw [Finset.mul_sum,show 2*((m:ℝ)+1) = ∑ _i : Fin (Module.finrank ℝ (T x)), (2:ℝ) by
    simp [he,mul_comm],← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sum_energy
    (D.connection (D.gradient u) x (g.orthonormalBasis x i) - g.orthonormalBasis x i)
    (g.orthonormalBasis x i)
  rw [sub_add_cancel,real_inner_self_eq_norm_sq (g.orthonormalBasis x i),
    (g.orthonormalBasis x).norm_eq_one,one_pow,mul_one] at h
  exact h

omit [MeasurableSpace X] [BorelSpace X] in
theorem hessianSq_scalar (D : LeviCivitaData g) (u : X → ℝ) (x : X) (r : ℝ) :
    hessianSq D (fun y => r*u y) x = r^2*hessianSq D u x := by
  simp only [hessianSq,D.hessian_const_mul,mul_pow,Finset.mul_sum]

def radialRemainder (D : LeviCivitaData g) (q : X) (u f : X → ℝ) (y : X) : ℝ :=
  radialAction D u f y - (f y - f q)

variable {f : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem remainder_smooth (D : LeviCivitaData g) (q : X)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (radialRemainder D q u f) :=
  (radialAction_smooth D hu hf).sub (hf.sub contMDiff_const)

omit [MeasurableSpace X] [BorelSpace X] in
theorem remainder_energy (D : LeviCivitaData g) (q : X)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    g.tangentNorm x (D.gradient (radialRemainder D q u f) x)^2 ≤
      2*energy D u x*hessianSq D f x + 2*energy D f x*hessianError D u x := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hz : D.gradient (fun _ => f q) x = 0 := by
    apply (g.inner_isInvertible x).injective
    ext z
    rw [D.inner_gradient,mvfderiv_const,map_zero]
  have hd : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => f y - f q) := hf.sub contMDiff_const
  unfold radialRemainder
  rw [gradNorm_sq,energy,gradient_subtract D (radialAction_smooth D hu hf) hd,
    gradient_subtract D hf contMDiff_const,hz,sub_zero,gradient_radialAction D hu hf,add_sub_assoc]
  rw [mul_assoc,mul_assoc 2]
  exact (sum_energy (D.connection (D.gradient f) x (D.gradient u x))
    (D.connection (D.gradient u) x (D.gradient f x) - D.gradient f x)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hessianSq_apply D hf x (D.gradient u x)) (by norm_num))
    (mul_le_mul_of_nonneg_left (hessian_error_apply D u x (D.gradient f x)) (by norm_num)))

end CheegerColding.ConePotential
