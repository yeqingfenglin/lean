import Mathlib.Analysis.Calculus.Deriv.Prod
import KahlerRigidity.UniformDynamicsCoordinates

/-!
# Weighted dilations and the scalar evolution equation
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology ContDiff Manifold

namespace KahlerRigidity.UniformDynamics

open CheegerColding CheegerColding.HolomorphicImage

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {E : Set (X → ℂ)} {w : (X → ℂ) → ℝ}

local notation "A" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ, Fin n → ℂ)
local notation "C" => 𝓘(ℂ,ℂ)

def factor (a t : ℝ) : ℂ := (Real.exp (a*t) : ℂ)

@[simp] theorem factor_zero (a : ℝ) : factor a 0 = 1 := by simp [factor]

theorem factor_add (a s t : ℝ) : factor a (s+t) = factor a s * factor a t := by
  simp [factor,mul_add,Real.exp_add]

theorem factor_inverse (a t : ℝ) : factor a t * factor a (-t) = 1 := by
  rw [←factor_add,add_neg_cancel,factor_zero]

theorem factor_deriv (a t : ℝ) : HasDerivAt (factor a) ((a:ℂ) * factor a t) t := by
  simpa only [factor,Complex.ofReal_mul,mul_one,mul_comm] using! (((hasDerivAt_id' t).const_mul a).exp).ofReal_comp

theorem factor_limit {a : ℝ} (ha : 0 < a) : Tendsto (factor a) atBot (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)
  simpa only [Complex.ofReal_zero] using!
    (Complex.continuous_ofReal.tendsto 0).comp h

theorem evolve {a r : ℝ} {z : ℝ → ℂ} (hr : 0 < r)
    (h : ∀ t ∈ Metric.ball (0:ℝ) r, HasDerivAt z ((a:ℂ)*z t) t)
    {t : ℝ} (ht : t ∈ Metric.ball (0:ℝ) r) :
    z t = factor a t * z 0 := by
  let F := fun s => factor a (-s) * z s
  have hF (s : ℝ) (hs : s ∈ Metric.ball (0:ℝ) r) : HasDerivAt F 0 s := by
    convert! ((factor_deriv a (-s)).scomp s (hasDerivAt_id' s).neg).mul (h s hs) using 1
    simp only [Function.comp_apply,neg_smul,one_smul]
    ring
  have h' := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hF s hs).deriv) ht (Metric.mem_ball_self hr)
  change factor a (-t) * z t = factor a (-0) * z 0 at h'
  rw [neg_zero,factor_zero,one_mul] at h'
  rw [←h',←mul_assoc,factor_inverse,one_mul]

omit [MetricSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold J 1 X]

def scale (F : Fin n → E) (w : (X → ℂ) → ℝ) (t : ℝ) (z : A) : A :=
  fun i => factor (w (F i).val) t * z i

@[simp] theorem scale_zero (F : Fin n → E) (w : (X → ℂ) → ℝ) (z : A) :
    scale F w 0 z = z := by
  funext i
  simp [scale]

theorem scale_inverse (F : Fin n → E) (w : (X → ℂ) → ℝ) (t : ℝ) (z : A) :
    scale F w t (scale F w (-t) z) = z := by
  funext i
  simp only [scale,←mul_assoc,factor_inverse,one_mul]

theorem scale_deriv (F : Fin n → E) (w : (X → ℂ) → ℝ) (z : A) (t : ℝ) :
    HasDerivAt (fun s => scale F w s z)
      (fun i => (w (F i).val : ℂ) * scale F w t z i) t := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [scale,mul_assoc] using (factor_deriv (w (F i).val) t).mul_const (z i)

theorem scale_hol (F : Fin n → E) (w : (X → ℂ) → ℝ) (t : ℝ) :
    MDifferentiable J J (scale F w t) := by
  suffices Differentiable ℂ (scale F w t) from this.mdifferentiable
  exact differentiable_pi.mpr fun i => (differentiable_apply i).const_mul _

end KahlerRigidity.UniformDynamics
