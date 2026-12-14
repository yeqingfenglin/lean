import KahlerRigidity.LiuPluriharmonic
import PoincareLib.Geometry.Manifold.ContDiff.Extension
import PoincareLib.Geometry.Riemannian.ScalarOperators.Locality
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition
import PoincareLib.Geometry.Riemannian.ScalarOperators.Product
import PoincareLib.Geometry.Riemannian.ScalarOperators.Extrema
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic tests in a complex tangent plane

Logarithms are taken only on neighborhoods of positive values. All derivatives
are those of the Levi-Civita connection. The use of smooth extensions lets us
apply global chain rules to functions given only as germs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

private theorem extend_log {u : X → ℝ} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U) (hpos : 0 < u x) :
    ∃ F : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] Real.log ∘ u := by
  let V := U ∩ u ⁻¹' Ioi 0
  have hV : IsOpen V := hu.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  apply Poincare.Manifold.exists_contMDiff_eq_near hV _ (show x ∈ V from ⟨hx,hpos⟩)
  intro y hy
  exact ((Real.contDiffAt_log.mpr (show 0 < u y from hy.2).ne').comp_contMDiffAt
    (hu.contMDiffAt (hU.mem_nhds hy.1))).contMDiffWithinAt

/-- Hessian of a logarithm, with denominators cleared. -/
theorem hessian_log (D : LeviCivitaData g) {u : X → ℝ} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U) (hpos : 0 < u x)
    (v : TangentSpace (𝓡 n) x) :
    u x ^ 2 * D.hessian (Real.log ∘ u) x v v =
      u x * D.hessian u x v v - (mvfderiv (𝓡 n) u x v)^2 := by
  obtain ⟨F,hF,he⟩ := extend_log hU hx hu hpos
  have hex : Real.exp ∘ F =ᶠ[𝓝 x] u := by
    filter_upwards [he, (hu.contMDiffAt (hU.mem_nhds hx)).continuousAt.eventually
      (lt_mem_nhds hpos)] with y hy hp
    simp only [Function.comp_apply, hy, Real.exp_log (show 0 < u y from hp)]
  have hval : Real.exp (F x) = u x := hex.self_of_nhds
  have he₂ := D.hessian_comp hF Real.contDiff_exp x v v
  rw [D.hessian_eq_of_eventuallyEq hex, Real.deriv_exp, Real.deriv_exp, hval] at he₂
  have he₁ := D.gradient_comp ((hF x).mdifferentiableAt (by simp)) (Real.differentiableAt_exp)
  have hd : mvfderiv (𝓡 n) u x v = u x * mvfderiv (𝓡 n) F x v := by
    rw [← Poincare.mvfderiv_eq_of_eventuallyEq hex, ← D.inner_gradient, he₁,
      Real.deriv_exp, hval, map_smul, smul_apply, smul_eq_mul, D.inner_gradient]
  rw [← D.hessian_eq_of_eventuallyEq he, he₂, hd]
  ring

/-- A strictly negative logarithmic trace of the upper support rules out
a positive-slope contact with a function of zero logarithmic trace. -/
theorem no_log_contact_on (D : LeviCivitaData g) {u ρ : X → ℝ} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U) (hpos : 0 < u x)
    (hρ : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U) (hp : 0 < ρ x)
    (v w : TangentSpace (𝓡 n) x)
    (hz : D.hessian (Real.log ∘ u) x v v + D.hessian (Real.log ∘ u) x w w = 0)
    (hneg : D.hessian (Real.log ∘ ρ) x v v + D.hessian (Real.log ∘ ρ) x w w < 0)
    {b : ℝ} (hb : 0 < b) :
    ¬ IsLocalMax (fun y => Real.log (u y) + (-2*b) * Real.log (ρ y)) x := by
  intro hmax
  obtain ⟨F,hF,he⟩ := extend_log hU hx hu hpos
  obtain ⟨G,hG,hg⟩ := extend_log hU hx hρ hp
  have hG' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-2*b) * G y) :=
    contMDiff_const.mul hG
  have hm : IsLocalMax (fun y => F y + (-2*b) * G y) x := by
    filter_upwards [he,hg,hmax] with y hy hy' hle
    rw [hy, hy', he.self_of_nhds, hg.self_of_nhds]
    exact hle
  have htest (z : TangentSpace (𝓡 n) x) :
      D.hessian (Real.log ∘ u) x z z + (-2*b) * D.hessian (Real.log ∘ ρ) x z z ≤ 0 := by
    have h := D.hessian_nonpos_of_isLocalMax (f := fun y => F y + (-2*b) * G y)
      (hF.add hG') hm z
    rw [D.hessian_add hF hG', D.hessian_const_mul, D.hessian_eq_of_eventuallyEq he,
      D.hessian_eq_of_eventuallyEq hg] at h
    exact h
  linarith only [htest v, htest w, hz, mul_neg_of_pos_of_neg hb hneg]

/-- Contact test with a globally smooth first function. -/
theorem no_log_contact (D : LeviCivitaData g) {u ρ : X → ℝ} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : 0 < u x)
    (hρ : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U) (hp : 0 < ρ x)
    (v w : TangentSpace (𝓡 n) x)
    (hz : D.hessian (Real.log ∘ u) x v v + D.hessian (Real.log ∘ u) x w w = 0)
    (hneg : D.hessian (Real.log ∘ ρ) x v v + D.hessian (Real.log ∘ ρ) x w w < 0)
    {b : ℝ} (hb : 0 < b) :
    ¬ IsLocalMax (fun y => Real.log (u y) + (-2*b) * Real.log (ρ y)) x :=
  no_log_contact_on D hU hx hu.contMDiffOn hpos hρ hp v w hz hneg hb

private theorem log_pair_algebra (a b c d e f l k : ℝ)
    (he : e + f = 0) (hl : l + k = 0) :
    (a*a + b*b) * ((a*e + a*e + c*c + c*c) + (b*l + b*l + d*d + d*d)) -
      (a*c + a*c + (b*d + b*d))^2 +
    ((a*a + b*b) * ((a*f + a*f + -d * -d + -d * -d) + (b*k + b*k + c*c + c*c)) -
      (a * -d + a * -d + (b*c + b*c))^2) = 0 := by
  rw [show f = -e by linarith, show k = -l by linarith]
  ring

/-- Pluriharmonicity of the logarithm of the squared modulus on an open
domain away from zeros. Only the values and first two derivatives of the
smooth extensions at the given point enter the calculation. -/
theorem ParallelComplexStructure.log_pair_on {D : LeviCivitaData g}
    (K : ParallelComplexStructure D) {u v : X → ℝ} {Ω : Set X} (hΩ : IsOpen Ω)
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω) (hv : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ v Ω)
    (hcr : ∀ y ∈ Ω, ∀ w, mvfderiv (𝓡 n) u y (K.J y w) = -mvfderiv (𝓡 n) v y w)
    {x : X} (hx : x ∈ Ω) (hp : 0 < u x * u x + v x * v x)
    (w : TangentSpace (𝓡 n) x) :
    let f := fun y => u y * u y + v y * v y
    D.hessian (Real.log ∘ f) x w w + D.hessian (Real.log ∘ f) x (K.J x w) (K.J x w) = 0 := by
  obtain ⟨h₃,h₄⟩ := K.hessian_pair_on hΩ hu hv hcr hx w
  have him : mvfderiv (𝓡 n) v x (K.J x w) = mvfderiv (𝓡 n) u x w := by
    have h := hcr x hx (K.J x w)
    rw [K.sq, map_neg] at h
    exact neg_injective h.symm
  obtain ⟨U,hU,eu⟩ := Poincare.Manifold.exists_contMDiff_eq_near hΩ hu hx
  obtain ⟨V,hV,ev⟩ := Poincare.Manifold.exists_contMDiff_eq_near hΩ hv hx
  let F := fun y => U y * U y + V y * V y
  intro f
  have he : Real.log ∘ F =ᶠ[𝓝 x] Real.log ∘ f := by
    filter_upwards [eu, ev] with y hy hz
    simp only [Function.comp_apply, F, f, hy, hz]
  rw [← D.hessian_eq_of_eventuallyEq he, ← D.hessian_eq_of_eventuallyEq he]
  have hp' : 0 < F x := by
    simpa only [F, eu.self_of_nhds, ev.self_of_nhds] using hp
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F := (hU.mul hU).add (hV.mul hV)
  have h₁ := (hU x).mdifferentiableAt (by simp)
  have h₂ := (hV x).mdifferentiableAt (by simp)
  have hdu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => U y * U y) x := h₁.mul h₁
  have hdv : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => V y * V y) x := h₂.mul h₂
  have h := hessian_log D isOpen_univ (mem_univ x) hF.contMDiffOn hp'
  apply (mul_left_cancel₀ (pow_ne_zero 2 hp'.ne'))
  rw [mul_zero, mul_add, h w, h (K.J x w)]
  unfold F
  simp only [D.hessian_add (f := fun y => U y * U y) (h := fun y => V y * V y)
      (hU.mul hU) (hV.mul hV), D.hessian_mul hU hU, D.hessian_mul hV hV,
    mvfderiv_fun_add hdu hdv, mvfderiv_fun_mul h₁ h₁, mvfderiv_fun_mul h₂ h₂,
    D.hessian_eq_of_eventuallyEq eu, D.hessian_eq_of_eventuallyEq ev,
    Poincare.mvfderiv_eq_of_eventuallyEq eu, Poincare.mvfderiv_eq_of_eventuallyEq ev,
    add_apply, smul_apply, smul_eq_mul, hcr x hx w, him]
  exact log_pair_algebra _ _ _ _ _ _ _ _ h₃ h₄

/-- The logarithmic trace identity for a global Cauchy–Riemann pair. -/
theorem ParallelComplexStructure.log_pair {D : LeviCivitaData g}
    (K : ParallelComplexStructure D) {u v : X → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hcr : K.IsCR u v) {x : X} (hp : 0 < u x * u x + v x * v x)
    (w : TangentSpace (𝓡 n) x) :
    let f := fun y => u y * u y + v y * v y
    D.hessian (Real.log ∘ f) x w w + D.hessian (Real.log ∘ f) x (K.J x w) (K.J x w) = 0 :=
  K.log_pair_on isOpen_univ hu.contMDiffOn hv.contMDiffOn (fun y _ => hcr y) (mem_univ x) hp w

end KahlerRigidity.Liu
