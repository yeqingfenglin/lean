import PDEWeak.LowerTests
import PDEWeak.ViscosityTrace
import PDEWeak.Rescaling
import PDEWeak.FrozenMatrix

/-!
# Comparison with a frozen determinant

A quadratic correction with coefficient A absorbs an oscillation of at
most A in the density root. At an upper contact, semipositivity of the
touching Hessian is obtained from the plurisubharmonic potential. At a
lower contact, the positive perturbation gives strict definiteness.
Only the comparison function is differentiated.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Metric Set TopologicalSpace InteriorCMA
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak

variable {n : ℕ} {o p : ComplexModel n} {u f v : ComplexModel n → ℝ} {r B A : ℝ}

private theorem quadratic_maximum {w : ComplexModel n → ℝ}
    (hw : ContinuousOn w (closedBall p r)) (hb : ∀ x ∈ sphere p r, w x ≤ B)
    (hmax : ∀ x ∈ ball p r,
      (∀ᶠ y in 𝓝 x, w y + A * dist y p ^ 2 ≤ w x + A * dist x p ^ 2) → False) :
    ∀ x ∈ closedBall p r, w x ≤ B + A * (r^2 - dist x p ^ 2) := by
  intro z hz
  let W (x : ComplexModel n) := w x + A * dist x p ^ 2
  have hc : ContinuousOn W (closedBall p r) :=
    hw.add (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).continuousOn
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨z,hz⟩ hc
  rcases (mem_closedBall.mp hx).eq_or_lt with he | hi
  · have hm' : w z + A * dist z p ^ 2 ≤ w x + A * dist x p ^ 2 := hm hz
    rw [he] at hm'
    linarith only [hm', hb x (mem_sphere.mpr he)]
  · have hxb := mem_ball.mpr hi
    exact (hmax x hxb (hm.isLocalMax (closedBall_mem_nhds_of_mem hxb))).elim

private theorem frozen_strict {Ω : Opens (ComplexModel n)}
    (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hf : ∀ x ∈ ball p r, ContinuousAt f x)
    (hr : 0 < r) (hs : closedBall p r ⊆ Ω)
    (hvc : ContinuousOn v (closedBall p r)) (hv : ∀ x ∈ ball p r, ContDiffAt ℝ 2 v x)
    (hpos : ∀ x ∈ ball p r, (complexHessian v x).PosSemidef)
    (hdet : ∀ x ∈ ball p r, (complexHessian v x).det.re = f p)
    (hA : 0 < A) (hosc : ∀ x ∈ ball p r, |root f x - root f p| < A)
    (hb : ∀ x ∈ sphere p r, |u x - v x| ≤ B) :
    ∀ x ∈ closedBall p r, |u x - v x| ≤ B + A * (r^2 - dist x p ^ 2) := by
  have root_data (x : ComplexModel n) (hx : x ∈ ball p r) :
      0 ≤ root f x ∧ root f x ^ n = f x := by
    have hx0 := h.nonneg_at (hs (ball_subset_closedBall hx))
      (hf x hx).upperSemicontinuousAt
    exact ⟨Real.rpow_nonneg hx0 _, Real.rpow_inv_natCast_pow hx0 hn.ne'⟩
  obtain ⟨hp0, hpow⟩ := root_data p (mem_ball_self hr)
  have huc := hu.mono hs
  intro z hz
  apply abs_sub_le_iff.mpr
  constructor
  · refine quadratic_maximum (huc.sub hvc)
      (fun x hx => (abs_sub_le_iff.mp (hb x hx)).1) ?_ z hz
    intro x hx hm
    let c := v x - A * dist x p ^ 2 - u x
    obtain ⟨hd, hH⟩ := tilt_hessian (hv x hx) p A c
    have he : tilt v p A c x = u x := by unfold tilt c; ring
    have hle : ∀ᶠ y in 𝓝 x, u y ≤ tilt v p A c y := by
      filter_upwards [hm] with y hy
      unfold tilt c
      simp only [Pi.sub_apply] at hy
      linarith only [hy]
    have hxΩ := hs (ball_subset_closedBall hx)
    have hp := h.upper_psd_at hu hxΩ hd he hle
    have hD := h.upper_det hn hu hxΩ (hf x hx).lowerSemicontinuousAt hd hp he hle
    obtain ⟨hx0, hxpow⟩ := root_data x hx
    have hlt : root f p < root f x + A := by linarith only [(abs_lt.mp (hosc x hx)).1]
    have hq := det_floor_add_scalar hn hp hx0 (hxpow.le.trans hD) hA
    rw [hH, sub_add_cancel, hdet x hx, ← hpow] at hq
    exact (pow_lt_pow_left₀ hlt hp0 hn.ne').not_ge hq
  · refine quadratic_maximum (hvc.sub huc)
      (fun x hx => (abs_sub_le_iff.mp (hb x hx)).2) ?_ z hz
    intro x hx hm
    let c := v x - (-A) * dist x p ^ 2 - u x
    obtain ⟨hd, hH⟩ := tilt_hessian (hv x hx) p (-A) c
    rw [neg_smul, sub_neg_eq_add] at hH
    have he : tilt v p (-A) c x = u x := by unfold tilt c; ring
    have hle : ∀ᶠ y in 𝓝 x, tilt v p (-A) c y ≤ u y := by
      filter_upwards [hm] with y hy
      unfold tilt c
      simp only [Pi.sub_apply] at hy
      linarith only [hy]
    have hp : (complexHessian (tilt v p (-A) c) x).PosDef := by
      rw [hH]
      exact Matrix.PosDef.posSemidef_add (hpos x hx) (Matrix.PosDef.one.smul hA)
    have hD := h.lower_det hn hu (hs (ball_subset_closedBall hx))
      (hf x hx).upperSemicontinuousAt hd hp he hle
    rw [hH] at hD
    obtain ⟨hx0, hxpow⟩ := root_data x hx
    have hlt : root f x < root f p + A := by linarith only [(abs_lt.mp (hosc x hx)).2]
    have hq := det_floor_add_scalar hn (hpos x hx) hp0 (hpow.trans (hdet x hx).symm).le hA
    exact (pow_lt_pow_left₀ hlt hx0 hn.ne').not_ge ((hq.trans hD).trans hxpow.ge)

/-- Local form for Dirichlet replacements. It suffices for the replacement
to be continuous up to the sphere and twice continuously differentiable in
the open ball. The oscillation bound may be zero. -/
theorem BTSolution.frozen_comparison_local {Ω : Opens (ComplexModel n)}
    (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hf : ∀ x ∈ ball p r, ContinuousAt f x)
    (hr : 0 < r) (hs : closedBall p r ⊆ Ω)
    (hvc : ContinuousOn v (closedBall p r)) (hv : ∀ x ∈ ball p r, ContDiffAt ℝ 2 v x)
    (hpos : ∀ x ∈ ball p r, (complexHessian v x).PosSemidef)
    (hdet : ∀ x ∈ ball p r, (complexHessian v x).det.re = f p)
    (hosc : ∀ x ∈ ball p r, |root f x - root f p| ≤ A)
    (hb : ∀ x ∈ sphere p r, |u x - v x| ≤ B) :
    ∀ x ∈ closedBall p r, |u x - v x| ≤ B + A * (r^2 - dist x p ^ 2) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hosc p (mem_ball_self hr))
  intro x hx
  have ht : Tendsto (fun a : ℝ => B + a * (r^2 - dist x p ^ 2)) (𝓝[>] A)
      (𝓝 (B + A * (r^2 - dist x p ^ 2))) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact frozen_strict h hn hu hf hr hs hvc hv hpos hdet (hA.trans_lt ha)
    (fun y hy => (hosc y hy).trans_lt ha) hb x hx

/-- Supremum comparison with the solution for density frozen at p. -/
theorem BTSolution.frozen_comparison (h : BTSolution (interiorBall o) u f) (hn : 0 < n)
    (hu : Continuous u) (hf : Continuous f)
    (hr : 0 < r) (hs : closedBall p r ⊆ ball o 2)
    (hv : ContDiff ℝ 2 v)
    (hpos : ∀ x ∈ ball p r, (complexHessian v x).PosSemidef)
    (hdet : ∀ x ∈ ball p r, (complexHessian v x).det.re = f p)
    (hA : 0 < A) (hosc : ∀ x ∈ ball p r, |root f x - root f p| < A)
    (hb : ∀ x ∈ sphere p r, |u x - v x| ≤ B) :
    ∀ x ∈ closedBall p r, |u x - v x| ≤ B + A * (r^2 - dist x p ^ 2) :=
  frozen_strict h hn hu.continuousOn (fun _ _ => hf.continuousAt) hr hs
    hv.continuous.continuousOn (fun _ _ => hv.contDiffAt) hpos hdet hA hosc hb

end PDEWeak
