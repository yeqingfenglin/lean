import KahlerRigidity.ContactFields

/-!
# Scalar product and chain rules for the complex trace

The tests are local. In particular, the cutoff for a ball of radius R
may have poles at the boundary and at its center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

theorem inner_rotate_self (x : X) (a : TX x) : g.inner x a (K.J x a) = 0 := by
  linarith only [g.symm x a (K.J x a), K.skew x a a]

variable [T2Space X] {x : X} {f h : X → ℝ}

theorem planeTrace_add (hf : SmoothGerm n f x) (hh : SmoothGerm n h x) (a : TX x) :
    K.planeTrace (fun y => f y + h y) x a =
      K.planeTrace f x a + K.planeTrace h x a := by
  obtain ⟨F,hF,eF⟩ := hf.extend
  obtain ⟨H,hH,eH⟩ := hh.extend
  have he : (fun y => F y + H y) =ᶠ[𝓝 x] (fun y => f y + h y) := eF.add eH
  rw [← K.planeTrace_local he]
  simp only [planeTrace, D.hessian_add hF hH, D.hessian_eq_of_eventuallyEq eF,
    D.hessian_eq_of_eventuallyEq eH]
  ring

theorem planeTrace_sub (hf : SmoothGerm n f x) (hh : SmoothGerm n h x) (a : TX x) :
    K.planeTrace (fun y => f y - h y) x a =
      K.planeTrace f x a - K.planeTrace h x a := by
  have hneg : SmoothGerm n (fun y => -1 * h y) x := by
    filter_upwards [hh] with y hy
    exact contMDiffAt_const.mul hy
  rw [show (fun y => f y - h y) = (fun y => f y + -1 * h y) by
    funext y; ring, K.planeTrace_add hf hneg]
  unfold planeTrace
  rw [D.hessian_const_mul, D.hessian_const_mul]
  ring

theorem planeTrace_mul (hf : SmoothGerm n f x) (hh : SmoothGerm n h x) (a : TX x) :
    K.planeTrace (fun y => f y * h y) x a =
      f x * K.planeTrace h x a + h x * K.planeTrace f x a +
      2 * mvfderiv (𝓡 n) f x a * mvfderiv (𝓡 n) h x a +
      2 * mvfderiv (𝓡 n) f x (K.J x a) * mvfderiv (𝓡 n) h x (K.J x a) := by
  obtain ⟨F,hF,eF⟩ := hf.extend
  obtain ⟨H,hH,eH⟩ := hh.extend
  have he : (fun y => F y * H y) =ᶠ[𝓝 x] (fun y => f y * h y) := eF.mul eH
  rw [← K.planeTrace_local he]
  simp only [planeTrace, D.hessian_mul hF hH, D.hessian_eq_of_eventuallyEq eF,
    D.hessian_eq_of_eventuallyEq eH, eF.self_of_nhds, eH.self_of_nhds,
    Poincare.mvfderiv_eq_of_eventuallyEq eF, Poincare.mvfderiv_eq_of_eventuallyEq eH]
  ring

/-- A one-variable test of a pluriharmonic potential. -/
theorem planeTrace_comp (hf : SmoothGerm n f x) (hz : ∀ a, K.planeTrace f x a = 0)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) :
    K.planeTrace (b ∘ f) x (D.gradient f x) =
      deriv (deriv b) (f x) * (g.inner x (D.gradient f x) (D.gradient f x)) ^ 2 := by
  obtain ⟨F,hF,eF⟩ := hf.extend
  have he : b ∘ F =ᶠ[𝓝 x] b ∘ f := eF.fun_comp b
  rw [← K.planeTrace_local he]
  specialize hz (D.gradient f x)
  unfold planeTrace at hz ⊢
  simp only [D.hessian_comp hF hb, D.hessian_eq_of_eventuallyEq eF,
    Poincare.mvfderiv_eq_of_eventuallyEq eF, eF.self_of_nhds, ← D.inner_gradient,
    K.inner_rotate_self]
  linear_combination deriv b (f x) * hz

omit [T2Space X] [IsManifold (𝓡 n) ∞ X] in
theorem SmoothGerm.mul (hf : SmoothGerm n f x) (hh : SmoothGerm n h x) :
    SmoothGerm n (fun y => f y * h y) x := by
  filter_upwards [hf,hh] with y hy h'y
  exact hy.mul h'y

omit [T2Space X] [IsManifold (𝓡 n) ∞ X] in
theorem SmoothGerm.sub (hf : SmoothGerm n f x) (hh : SmoothGerm n h x) :
    SmoothGerm n (fun y => f y - h y) x := by
  filter_upwards [hf,hh] with y hy h'y
  exact hy.sub h'y

omit [T2Space X] [IsManifold (𝓡 n) ∞ X] in
theorem SmoothGerm.comp (hf : SmoothGerm n f x) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    SmoothGerm n (b ∘ f) x := by
  filter_upwards [hf] with y hy
  exact hb.contMDiff.contMDiffAt.comp y hy

/-- Weight used to cancel the length of the logarithmic gradient. -/
def radialWeight (t : ℝ) : ℝ := Real.exp (2*t)

theorem weight_smooth : ContDiff ℝ ∞ radialWeight :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

theorem weight_first : deriv radialWeight = fun t => 2 * radialWeight t := by
  funext t
  have h := ((hasDerivAt_id' t).const_mul (2:ℝ)).exp
  unfold radialWeight
  rw [h.deriv, mul_one, mul_comm]

theorem weight_second : deriv (deriv radialWeight) = fun t => 4 * radialWeight t := by
  rw [weight_first]
  funext t
  have h := (((weight_smooth.differentiable (by simp)) t).hasDerivAt.const_mul (2:ℝ)).deriv
  rw [weight_first] at h
  rw [h]
  ring

theorem weight_pos (t : ℝ) : 0 < radialWeight t := Real.exp_pos _

theorem weighted_trace (hf : SmoothGerm n f x) (hz : ∀ a, K.planeTrace f x a = 0)
    (hh : SmoothGerm n h x) :
    K.planeTrace (fun y => radialWeight (f y) * h y) x (D.gradient f x) =
    radialWeight (f x) * (K.planeTrace h x (D.gradient f x) +
      4 * g.inner x (D.gradient f x) (D.gradient f x) *
        mvfderiv (𝓡 n) h x (D.gradient f x) +
      4 * (g.inner x (D.gradient f x) (D.gradient f x)) ^ 2 * h x) := by
  have hw (a : TX x) : mvfderiv (𝓡 n) (radialWeight ∘ f) x a =
      (2 * radialWeight (f x)) * g.inner x (D.gradient f x) a := by
    rw [← D.inner_gradient, D.gradient_comp
      ((Filter.Eventually.self_of_nhds hf).mdifferentiableAt (by simp))
      (weight_smooth.differentiable (by simp) _), weight_first, map_smul,
      smul_apply, smul_eq_mul]
  change K.planeTrace (fun y => (radialWeight ∘ f) y * h y) x _ = _
  rw [K.planeTrace_mul (hf.comp weight_smooth) hh, K.planeTrace_comp hf hz _ weight_smooth,
    weight_second, hw, hw, K.inner_rotate_self, Function.comp_apply]
  ring

end KahlerRigidity.Liu.ParallelComplexStructure
