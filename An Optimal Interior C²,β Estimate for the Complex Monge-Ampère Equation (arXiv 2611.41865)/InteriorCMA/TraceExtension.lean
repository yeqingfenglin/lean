import InteriorCMA.ApproxGreen
import InteriorCMA.ClassicalMixed

/-!
# Extending the scalar spherical trace identity to C¹ charts

Green averaging approximates compactly supported C¹ functions in the
uniform C¹ norm. A second fixed-radius Green average has an operator
norm estimate on the Hessian error, so the spherical identity passes
to the limit. The statements here separate this approximation step
from the global C² identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Metric Set Filter MeasureTheory
open scoped Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA
namespace Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E → ℝ} {t B : ℝ}

theorem sphere_stability [Nontrivial E] (hu : Continuous u) (hv : Continuous v)
    (h : ∀ y, |v y - u y| ≤ B) (t : ℝ) (x : E) :
    |sphereMean v t x - sphereMean u t x| ≤ B := by
  let μ := (volume : Measure E).toSphere
  let F (w : E → ℝ) (y : sphere (0:E) 1) := (w (x+t • (y:E)) + w (x-t • (y:E))) / 2
  have hi (w : E → ℝ) (hw : Continuous w) : Integrable (F w) μ :=
    Continuous.integrable_of_hasCompactSupport (by unfold F; fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have he : sphereMean v t x - sphereMean u t x = ⨍ y, F v y - F u y ∂μ := by
    change (⨍ y, F v y ∂μ) - (⨍ y, F u y ∂μ) = _
    rw [average_eq,average_eq,average_eq,integral_sub (hi v hv) (hi u hu),smul_sub]
  have hb (y : sphere (0:E) 1) : -B ≤ F v y - F u y ∧ F v y - F u y ≤ B := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (h (x+t • (y:E)))
    obtain ⟨h₃,h₄⟩ := abs_le.mp (h (x-t • (y:E)))
    unfold F
    constructor <;> linarith
  have hd := (hi v hv).sub (hi u hu)
  obtain ⟨z,hz⟩ := exists_le_average (Measure.toSphere_ne_zero _) hd
  obtain ⟨y,hy⟩ := exists_average_le (Measure.toSphere_ne_zero _) hd
  rw [he]
  exact abs_le.mpr ⟨(hb z).1.trans hz,hy.trans (hb y).2⟩

theorem sphere_local {o x : E} (he : EqOn u v (closedBall o (7/4)))
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1) :
    sphereMean u t x = sphereMean v t x := by
  have hin (w : E) (hw : ‖w‖ = t) : x+w ∈ closedBall o (7/4) := by
    have h : dist (x+w) x = t := by rw [dist_eq_norm, add_sub_cancel_left,hw]
    exact mem_closedBall.mpr (by linarith [dist_triangle (x+w) x o,mem_closedBall.mp hx])
  unfold sphereMean
  congr 1
  funext y
  have hw : ‖t • (y:E)‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp y.property,mul_one]
  rw [sub_eq_add_neg,he (hin _ hw),he (hin (-(t • (y:E))) (by rw [norm_neg,hw]))]

private theorem tendsto_error {X : Type*} [NormedAddCommGroup X]
    (w : ℕ → X) (y : X) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ j, ‖w j - y‖ ≤ r j) :
    Tendsto w atTop (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hr.eventually (gt_mem_nhds hε)] with j hj
  rw [dist_eq_norm]
  exact (h j).trans_lt hj

variable {n : ℕ}

theorem trace_compact [NeZero n] {w : ComplexModel n → ℝ}
    (h : ∀ p : ComplexModel n → ℝ, ContDiff ℝ 2 p → ∀ s, 0 < s → ∀ z,
      sphereMean p s z - p z = s^2 / (n:ℝ) * (averageHessian p s z).trace.re)
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (ht : 0 < t) (x : ComplexModel n) :
    sphereMean w t x - w x = t^2 / (n:ℝ) * (averageHessian w t x).trace.re := by
  obtain ⟨p,r,hp,hr,hpos,hv,hd⟩ := green_C1_approx hw hc
  have hs : Tendsto (fun j => sphereMean (p j) t x) atTop (𝓝 (sphereMean w t x)) :=
    tendsto_error _ _ hr (fun j => by
      rw [Real.norm_eq_abs]
      exact sphere_stability hw.continuous (hp j).continuous (hv j) t x)
  have hu : Tendsto (fun j => p j x) atTop (𝓝 (w x)) :=
    tendsto_error _ _ hr (fun j => by rw [Real.norm_eq_abs]; exact hv j x)
  let A := 4*((Module.finrank ℝ (ComplexModel n):ℝ)+1)/t
  have hr' : Tendsto (fun j => A*r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul A
  have hd' := tendsto_error (X := Bilinear n)
    (fun j => fderiv ℝ (fderiv ℝ (green (p j) t)) x)
    (fderiv ℝ (fderiv ℝ (green w t)) x) hr'
    (green_hessian_error hw (fun j => (hp j).of_le (by norm_num)) hpos hd ht x)
  have hh := ((testTrace (1 : Herm n)).continuous.tendsto _).comp hd'
  simp only [Function.comp_def,testTrace_eq,Matrix.one_mul] at hh
  have hlim : Tendsto (fun j => sphereMean (p j) t x - p j x) atTop
      (𝓝 (t^2 / (n:ℝ) * (averageHessian w t x).trace.re)) := by
    simp_rw [fun j => h _ (hp j) _ ht x]
    exact hh.const_mul _
  exact tendsto_nhds_unique (hs.sub hu) hlim

theorem trace_local [NeZero n] {w : ComplexModel n → ℝ} {o x : ComplexModel n}
    (h : ∀ p : ComplexModel n → ℝ, ContDiff ℝ 2 p → ∀ s, 0 < s → ∀ z,
      sphereMean p s z - p z = s^2 / (n:ℝ) * (averageHessian p s z).trace.re)
    (hw : ContDiffOn ℝ 1 w (ball o 2))
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hx : x ∈ closedBall o 1) :
    sphereMean w t x - w x = t^2 / (n:ℝ) * (averageHessian w t x).trace.re := by
  obtain ⟨v,hv,hc,he⟩ := extension_compact hw
  have hg := green_congr_local he ht ht1 hx
  have hd : fderiv ℝ (fderiv ℝ (green w t)) x = fderiv ℝ (fderiv ℝ (green v t)) x :=
    hg.fderiv.fderiv_eq
  have heq : averageHessian w t x = averageHessian v t x := by
    unfold averageHessian
    rw [← complexPart_eq,← complexPart_eq,hd]
  rw [sphere_local he ht ht1 hx, he (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 7/4) hx),
    heq]
  exact trace_compact h hv hc ht x

end Regularity
end InteriorCMA
