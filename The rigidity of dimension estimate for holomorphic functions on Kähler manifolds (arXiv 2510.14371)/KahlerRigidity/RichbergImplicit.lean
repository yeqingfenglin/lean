import KahlerRigidity.RichbergLevel

/-!
# Smooth dependence of the finite maximum

At a solution of the level equation at least one derivative is strictly
positive. The partial derivative with respect to the common height is
therefore invertible. The implicit function theorem gives a smooth branch.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Filter
open scoped ContDiff Topology

namespace KahlerRigidity.Richberg

variable {ι : Type*} [Fintype ι]
local notation "P" => (ι → ℝ)

theorem slice_deriv (b a : P) (t : ℝ) :
    HasDerivAt (fun s => level b (a,s)) (-(∑ i, slopeWeight b a t i)) t := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have hh : HasDerivAt (fun s => b i * (a i - s)) (b i * (0-1)) t :=
    ((hasDerivAt_const t (a i)).sub (hasDerivAt_id' t)).const_mul _
  simpa only [slopeWeight,zero_sub,mul_neg,mul_one,Function.comp_def] using!
    (ramp_deriv (b i * (a i - t))).comp t hh

theorem invertible_scalar (f : ℝ →L[ℝ] ℝ) (h : f 1 ≠ 0) : f.IsInvertible := by
  have e (x : ℝ) : f x = x * f 1 := by simpa only [smul_eq_mul,mul_one] using f.map_smul x 1
  have hin : Function.Injective f := fun x y hxy => by
    rw [e x,e y] at hxy
    exact mul_right_cancel₀ h hxy
  have hsur : Function.Surjective f := fun y =>
    ⟨y / f 1,(e _).trans (div_mul_cancel₀ _ h)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hin)
    (LinearMap.range_eq_top.mpr hsur),rfl⟩

theorem level_smooth_branch {a b : ι → ℝ} {t : ℝ}
    (hb : ∀ i, 0 < b i) (he : level b (a,t) = ramp 1) :
    ∃ f : P → ℝ, ContDiffAt ℝ ∞ f a ∧ ∀ᶠ c in 𝓝 a, level b (c,f c) = ramp 1 := by
  have h : ContDiffAt ℝ ∞ (level b) (a,t) := (level_smooth b).contDiffAt
  have hinv : ((fderiv ℝ (level b) (a,t)).comp (ContinuousLinearMap.inr ℝ P ℝ)).IsInvertible := by
    apply invertible_scalar
    have hg : HasDerivAt (fun u => (a,u)) (0,1) t :=
      (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)
    have h₁ := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hg
    have hz := h₁.unique (slice_deriv b a t)
    change fderiv ℝ (level b) (a,t) (0,1) ≠ 0
    rw [hz]
    exact neg_ne_zero.mpr (slopeWeight_sum_pos hb he).ne'
  refine ⟨h.implicitFunction (by simp) hinv,h.contDiffAt_implicitFunction _ _,?_⟩
  filter_upwards [h.eventually_apply_implicitFunction (by simp) hinv] with c hc
  exact hc.trans he

end KahlerRigidity.Richberg
