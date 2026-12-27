import PDEWeak.LLZHarmonic
import PDEWeak.LLZCampanatoJets

/-!
# Quadratic approximation of harmonic functions

The quadratic Taylor polynomial of a harmonic function is harmonic.
The third derivative bound gives a cubic error on the half ball by two
applications of the mean value inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
open Metric Laplacian InnerProductSpace
open scoped ContDiff
noncomputable section
namespace PDEWeak.Campanato

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {o x : E} {r M : ℝ} {v : E → ℝ}

theorem poly_fderiv (o : E) (c : ℝ) (L : E →L[ℝ] ℝ) (H : Hess E)
    (hH : ∀ a b, H a b = H b a) :
    ∀ x, HasFDerivAt (fun y => poly c L H (y-o)) (L + H (x-o)) x := by
  intro x
  have hp : HasFDerivAt (fun z => z - o) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const o
  have ha := (L.hasFDerivAt.comp x hp).const_add c
  have hb := ((H.hasFDerivAt.comp x hp).clm_apply hp).const_mul (1/2:ℝ)
  convert! ha.add hb using 1
  ext w
  change L w + H (x-o) w = L w + (1/2:ℝ) * (H (x-o) w + H w (x-o))
  rw [hH w]
  ring

theorem poly_hessian (o : E) (c : ℝ) (L : E →L[ℝ] ℝ) (H : Hess E)
    (hH : ∀ a b, H a b = H b a) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => poly c L H (y-o))) x = H := by
  rw [funext fun y => (poly_fderiv o c L H hH y).fderiv]
  exact ((H.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const o)).const_add L).fderiv

theorem quadratic_error (hv : ContDiff ℝ 2 v) (x o : E)
    (hM : 0 ≤ M) (hh : ∀ y ∈ closedBall o (dist x o),
      ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) o‖ ≤ M) :
    |v x - poly (v o) (fderiv ℝ v o) (fderiv ℝ (fderiv ℝ v) o) (x-o)| ≤
      M * dist x o ^ 2 := by
  let L := fderiv ℝ v o
  let H := fderiv ℝ (fderiv ℝ v) o
  let q (y : E) := poly (v o) L H (y-o)
  have hH : ∀ a b, H a b = H b a := hv.contDiffAt.isSymmSndFDerivAt (by simp)
  have hq (y : E) : HasFDerivAt q (L + H (y-o)) y := poly_fderiv o _ _ _ hH y
  have ho : o ∈ closedBall o (dist x o) := mem_closedBall_self dist_nonneg
  have hd := hv.differentiable (by norm_num)
  have hv' := (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hgrad (y : E) (hy : y ∈ closedBall o (dist x o)) :
      ‖fderiv ℝ (v-q) y‖ ≤ M * dist x o := by
    rw [((hd y).hasFDerivAt.sub (hq y)).fderiv, ← sub_sub]
    have h := (convex_closedBall o (dist x o)).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hv' z) hh ho hy
    rw [← dist_eq_norm y o] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hM)
  have h := (convex_closedBall o (dist x o)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := v-q) (fun y _ => (hd y).sub (hq y).differentiableAt) hgrad ho
    (mem_closedBall.mpr le_rfl)
  have hqo : q o = v o := by simp [q, poly]
  rw [Pi.sub_apply, Pi.sub_apply, hqo, sub_self, sub_zero, Real.norm_eq_abs, ← dist_eq_norm,
    mul_assoc, ← sq] at h
  exact h

end PDEWeak.Campanato

namespace PDEWeak
open Campanato
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem harmonic_cubic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ ∞ v → (∀ x, Δ v x = 0) →
      ∀ (o : E) (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ x ∈ closedBall o r, |v x| ≤ M) → ∀ x ∈ closedBall o (r/2),
      |v x - poly (v o) (fderiv ℝ v o) (fderiv ℝ (fderiv ℝ v) o) (x-o)| ≤
        C*M/r^3 * dist x o ^ 3 := by
  obtain ⟨C,hC,h⟩ := harmonic_derivative_bounds E
  refine ⟨C,hC,?_⟩
  intro v hv hΔ o r M hr hM hb x hx
  have h3 := h v hv hΔ o r M hr hM hb
  have hd := (hv.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hbound (y : E) (hy : y ∈ closedBall o (dist x o)) :
      ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) o‖ ≤ C*M/r^3 * dist x o := by
    have h' := (convex_closedBall o (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ v))
      (fun z _ => hd.differentiable (by simp) z) (fun z hz => (h3 z hz).2.2)
      (mem_closedBall_self (half_pos hr).le) (closedBall_subset_closedBall
        (mem_closedBall.mp hx) hy)
    rw [← dist_eq_norm y o] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (by positivity))
  exact (quadratic_error (contDiff_infty.mp hv 2) x o (by positivity) hbound).trans_eq
    (by ring)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem harmonic_quadratic {v : E → ℝ} (hv : ContDiff ℝ 2 v) (o : E)
    (hΔ : Δ v o = 0) (x : E) :
    Δ (fun y => poly (v o) (fderiv ℝ v o) (fderiv ℝ (fderiv ℝ v) o) (y-o)) x = 0 := by
  have hs : ∀ a b, fderiv ℝ (fderiv ℝ v) o a b = fderiv ℝ (fderiv ℝ v) o b a :=
    hv.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [← hΔ, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, poly_hessian o _ _ _ hs]

end PDEWeak
