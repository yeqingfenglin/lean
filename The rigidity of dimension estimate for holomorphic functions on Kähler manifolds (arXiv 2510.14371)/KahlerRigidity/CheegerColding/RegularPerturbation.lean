import KahlerRigidity.Manifold
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Set.Infinite

/-!
# A regular perturbation of a polynomial-growth map

In a pencil of linear maps with one invertible direction the singular
parameters are eigenvalues of a single endomorphism. Avoiding that
finite set gives perturbations of arbitrarily small size on a compact
ball, without increasing the growth degree.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Set Metric
open scoped Manifold

private theorem regular_pencil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (A B : V →L[ℂ] V) (hb : B.IsInvertible)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℂ, ‖a‖ < ε ∧ (A - a • B).IsInvertible := by
  obtain ⟨L,rfl⟩ := hb
  let T : Module.End ℂ V := L.symm.toLinearEquiv.toLinearMap.comp A.toLinearMap
  obtain ⟨r,hr,hn⟩ := (Set.Ioo_infinite hε).exists_notMem_finite
    (T.finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn)
  refine ⟨r,by rw [Complex.norm_real,Real.norm_of_nonneg hr.1.le]; exact hr.2,?_⟩
  let D := A - (r : ℂ) • (L : V →L[ℂ] V)
  have hi : Function.Injective D.toLinearMap := by
    refine (injective_iff_map_eq_zero D.toLinearMap).mpr ?_
    intro v hv
    by_contra hv'
    apply hn
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hv'⟩
    change A v - (r : ℂ) • L v = 0 at hv
    change L.symm (A v) = (r : ℂ) • v
    rw [sub_eq_zero.mp hv,map_smul,L.symm_apply_apply]
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

variable {n d : ℕ} {X : Type*} [MetricSpace X]
local notation "E" => Fin n → ℂ
local notation "I" => 𝓘(ℂ, E)
variable [ChartedSpace (Fin n → ℂ) X] {p : X}

theorem differentiable_of_coordinates {f : X → E}
    (hf : ∀ j, (fun y => f y j) ∈ O n p d) :
    MDifferentiable I I f := by
  have hc (j) : MDifferentiable I 𝓘(ℂ, ℂ) (fun y => f y j) := (hf j).1
  intro x
  rw [mdifferentiableAt_iff]
  exact ⟨continuousAt_pi.mpr fun j => (hc j x).continuousAt,
    differentiableWithinAt_pi.mpr fun j => (hc j x).differentiableWithinAt_writtenInExtChartAt⟩

/-- Given one regular growth map at a specified point, every growth
map can be uniformly approximated on a closed ball by maps of the
same growth degree which are regular at the specified point. -/
theorem regular_perturbation [ProperSpace X] [IsManifold I 1 X]
    (f g : X → E) (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    (hg : ∀ j, (fun y => g y j) ∈ O n p d)
    (x : X) (hreg : (mfderiv I I g x).IsInvertible)
    (q : X) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ F : X → E, (∀ j, (fun y => F y j) ∈ O n p d) ∧
      (mfderiv I I F x).IsInvertible ∧ ∀ y ∈ closedBall q r, dist (F y) (f y) ≤ δ := by
  have hf' := (differentiable_of_coordinates hf x).hasMFDerivAt
  have hg' := differentiable_of_coordinates hg
  obtain ⟨M,hM⟩ := (isCompact_closedBall q r).exists_bound_of_continuousOn
    hg'.continuous.continuousOn
  have hM0 := (norm_nonneg _).trans (hM q (mem_closedBall_self hr.le))
  have hp : 0 < M + 1 := by positivity
  let A : E →L[ℂ] E := mfderiv I I f x
  let B : E →L[ℂ] E := mfderiv I I g x
  obtain ⟨a,ha,hinv⟩ := regular_pencil A B hreg (div_pos hδ hp)
  refine ⟨f - a • g,fun j => (O n p d).sub_mem (hf j) ((O n p d).smul_mem a (hg j)),?_,?_⟩
  · have hD : HasMFDerivAt I I (f - a • g) x (A - a • B) :=
      ⟨hf'.1.sub ((hg' x).continuousAt.const_smul a),
        hf'.2.sub ((hg' x).hasMFDerivAt.2.const_smul a)⟩
    rw [hD.mfderiv]
    exact hinv
  · intro y hy
    change dist (f y - a • g y) (f y) ≤ δ
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
    exact (mul_le_mul_of_nonneg_left ((hM y hy).trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg a)).trans ((lt_div_iff₀ hp).mp ha).le

end KahlerRigidity.CheegerColding
