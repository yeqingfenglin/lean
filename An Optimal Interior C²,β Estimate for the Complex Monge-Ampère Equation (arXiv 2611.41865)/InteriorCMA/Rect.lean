import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Linarith

/-!
# Rectangular increments and Lipschitz gradients

The increment bound is closed under pointwise convergence. This will
allow two limits, with no convergence assumptions on the derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open Metric Set Filter
open scoped Topology
noncomputable section
namespace InteriorCMA.Poisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {o : E} {A B : ℝ}

def Rect (f : E → ℝ) (o : E) (A : ℝ) : Prop :=
  ∀ x ∈ ball o 1, ∀ y ∈ ball o 1, ∀ w : E, x+w ∈ ball o 1 → y+w ∈ ball o 1 →
    |(f (y+w)-f y)-(f (x+w)-f x)| ≤ A*‖w‖*dist y x

omit [NormedSpace ℝ E] in
theorem Rect.add (hf : Rect f o A) (hg : Rect g o B) :
    Rect (fun x => f x + g x) o (A+B) := by
  intro x hx y hy w hxw hyw
  have hf' := abs_le.mp (hf x hx y hy w hxw hyw)
  have hg' := abs_le.mp (hg x hx y hy w hxw hyw)
  apply abs_le.mpr
  constructor <;> linarith

omit [NormedSpace ℝ E] in
theorem Rect.scale (hf : Rect f o A) (c : ℝ) :
    Rect (fun x => c * f x) o (|c| * A) := by
  intro x hx y hy w hxw hyw
  rw [← mul_sub, ← mul_sub, ← mul_sub,abs_mul,show |c| * A*‖w‖*dist y x = |c| * (A*‖w‖*dist y x) by ring]
  exact mul_le_mul_of_nonneg_left (hf x hx y hy w hxw hyw) (abs_nonneg _)

omit [NormedSpace ℝ E] in
theorem Rect.limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → E → ℝ}
    (h : ∀ᶠ i in l, Rect (u i) o A)
    (ht : ∀ x ∈ ball o 1, Tendsto (fun i => u i x) l (𝓝 (f x))) : Rect f o A := by
  intro x hx y hy w hxw hyw
  apply le_of_tendsto (((ht _ hyw).sub (ht _ hy)).sub ((ht _ hxw).sub (ht _ hx))).abs
  exact h.mono fun i hi => hi x hx y hy w hxw hyw

theorem Rect.gradient (hf : Rect f o A) (hA : 0 ≤ A)
    (hd : ∀ z ∈ ball o 1, DifferentiableAt ℝ f z)
    (x : E) (hx : x ∈ ball o 1) (y : E) (hy : y ∈ ball o 1) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ A*dist y x := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have line z hz := ((hd z hz).hasFDerivAt.hasLineDerivAt (v := v)).tendsto_slope_zero_right
  have hin (z : E) (hz : z ∈ ball o 1) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ ball o 1 := by
    have hh : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    exact (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_ball.eventually_mem (by simpa using hz))
  rw [_root_.sub_apply, Real.norm_eq_abs]
  apply le_of_tendsto ((line y hy).sub (line x hx)).abs
  filter_upwards [hin x hx,hin y hy,self_mem_nhdsWithin] with t hxw hyw ht
  have hp : 0 < t := ht
  have hh := hf _ hx _ hy _ hxw hyw
  rw [norm_smul, Real.norm_of_nonneg hp.le,hv,mul_one] at hh
  change |t⁻¹ * (f (y+t • v)-f y) - t⁻¹ * (f (x+t • v)-f x)| ≤ A * dist y x
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  linarith

theorem rect_of_derivatives (df : Differentiable ℝ f)
    (ddf : Differentiable ℝ (fderiv ℝ f))
    (h : ∀ x ∈ ball o 1, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A) : Rect f o A := by
  intro x hx y hy w hxw hyw
  have hc := (convex_ball o 1)
  let S := ball o 1 ∩ (fun z => z+w) ⁻¹' ball o 1
  have hs : Convex ℝ S := hc.inter (hc.translate_preimage_left w)
  have hd (z : E) (_ : z ∈ S) :
      HasFDerivAt (fun z => f (z+w) - f z) (fderiv ℝ f (z+w) - fderiv ℝ f z) z := by
    simpa [Pi.sub_def,Function.comp_def] using! (((df (z+w)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const w)).sub
      (df z).hasFDerivAt)
  have hb (z : E) (hz : z ∈ S) :
      ‖fderiv ℝ (fun z => f (z+w) - f z) z‖ ≤ A*‖w‖ := by
    rw [(hd z hz).fderiv]
    simpa using hc.norm_image_sub_le_of_norm_fderiv_le (fun p _ => ddf p) h hz.1
      (show z+w ∈ ball o 1 from hz.2)
  rw [← Real.norm_eq_abs, dist_eq_norm]
  exact hs.norm_image_sub_le_of_norm_fderiv_le (fun z h => (hd z h).differentiableAt)
    hb ⟨hx,hxw⟩ ⟨hy,hyw⟩

theorem rect_sum {F : ℕ → E → ℝ} (N : ℕ) (df : ∀ j, Differentiable ℝ (F j))
    (ddf : ∀ j, Differentiable ℝ (fderiv ℝ (F j)))
    (h : ∀ x ∈ ball o 1, ∑ j ∈ Finset.range N, ‖fderiv ℝ (fderiv ℝ (F j)) x‖ ≤ A) :
    Rect (fun x => ∑ j ∈ Finset.range N, F j x) o A := by
  have d₁ (x : E) := HasFDerivAt.fun_sum (u := Finset.range N)
    (fun j _ => (df j x).hasFDerivAt)
  have d₂ (x : E) := HasFDerivAt.fun_sum (u := Finset.range N)
    (fun j _ => (ddf j x).hasFDerivAt)
  apply rect_of_derivatives (fun x => (d₁ x).differentiableAt)
  · rw [funext fun z => (d₁ z).fderiv]
    exact fun x => (d₂ x).differentiableAt
  · intro x hx
    rw [funext fun z => (d₁ z).fderiv,(d₂ x).fderiv]
    exact (norm_sum_le (Finset.range N) (fun j => fderiv ℝ (fderiv ℝ (F j)) x)).trans (h x hx)

end InteriorCMA.Poisson
