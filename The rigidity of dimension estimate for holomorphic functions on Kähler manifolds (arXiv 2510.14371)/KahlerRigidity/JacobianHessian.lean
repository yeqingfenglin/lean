import KahlerRigidity.JacobianGram
import KahlerRigidity.JacobianInverse
import KahlerRigidity.JacobianTrace

/-!
# Hessian of the logarithmic Gram determinant

The frame need only be a basis at the point under consideration. The
second derivative of the connection matrix includes the derivative of
the direction field, which cancels the connection term in the Hessian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : X}
open scoped Matrix.Norms.Operator Matrix
local notation "Mat" => Matrix ι ι ℝ

variable {U : ι → (y : X) → TangentSpace (𝓡 m) y} {A : (y : X) → TangentSpace (𝓡 m) y}

/-- Raising the second index converts the covariant derivative pairing
to the action of an endomorphism in the frame. -/
theorem connection_rows (D : LeviCivitaData g) (b : Module.Basis ι ℝ (TX x))
    (hb : ∀ i, b i = U i x) (v : TX x)
    (T : TX x →ₗ[ℝ] TX x) (ht : ∀ i, T (b i) = D.connection (U i) x v) :
    connectionMatrix D U x v = rows b T * gram g U x := by
  let L : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (g.inner x).toLinearMap
  have h := pairing_left b L T
  simp_rw [ht,hb] at h
  exact h

theorem cov_gram (D : LeviCivitaData g) (b : Module.Basis ι ℝ (TX x))
    (hb : ∀ i, b i = U i x) (A : TM)
    (T : TX x →ₗ[ℝ] TX x) (ht : ∀ i, T (b i) = D.connection (U i) x (A x)) :
    gram g (cov D A U) x = rows b T * gram g U x * (rows b T)ᵀ := by
  let L : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (g.inner x).toLinearMap
  have h := pairing_both b L T
  simp_rw [ht,hb] at h
  exact h

theorem hessian_logGram (D : LeviCivitaData g)
    (hu : ∀ i, SmoothField (U i) x) (ha : SmoothField A x)
    (h : IsUnit (gram g U x).det) (b : Module.Basis ι ℝ (TX x))
    (hb : ∀ i, b i = U i x) (T : TX x →ₗ[ℝ] TX x)
    (ht : ∀ i, T (b i) = D.connection (U i) x (A x)) :
    D.hessian (logGram g U) x (A x) (A x) =
      2 * (Matrix.trace (second D A U x * (gram g U x)⁻¹) -
        LinearMap.trace ℝ _ (T ∘ₗ T)) := by
  have hG := differentiable_gram g hu
  have hc : ContinuousAt (fun y => (gram g U y).det) x :=
    det_smooth.continuous.continuousAt.comp hG.continuousAt
  let H := fun y => connectionMatrix D U y (A y)
  have hd : MDifferentiableAt Iᵣ 𝓘(ℝ,Mat) H x :=
    (smooth_pairing (U := cov D A U) g (fun i => connection_reg D ha (hu i)) hu).mdifferentiableAt
      (by simp)
  have he : (fun y => mvfderiv Iᵣ (logGram g U) y (A y)) =ᶠ[𝓝 x]
      fun y => 2 * Matrix.trace (H y * (gram g U y)⁻¹) := by
    filter_upwards [hc.eventually_ne h.ne_zero,
      eventually_all.mpr (fun i => (hu i).eventually_nhds)] with y hy hr
    exact derivative_logGram D hr hy.isUnit (A y)
  rw [hessian_direction D ha (smooth_logGram g hu h), Poincare.mvfderiv_eq_of_eventuallyEq he,
    mvfderiv_const_mul, trace_derivative hG hd h, derivative_logGram D hu h]
  dsimp only [H]
  rw [derivative_connectionMatrix D hu ha, derivative_gram D hu,
    connection_rows D b hb _ T ht, cov_gram D b hb A T ht, inverse_simplify _ _ _ _
      (gram_transpose g U x) h, Matrix.trace_sub, Matrix.trace_add, rows_trace_square]
  ring

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
