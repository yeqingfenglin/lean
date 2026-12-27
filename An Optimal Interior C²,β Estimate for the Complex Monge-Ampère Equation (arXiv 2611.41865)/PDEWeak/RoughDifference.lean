import PDEWeak.RoughComplexMollify
import PDEWeak.RoughFlux

/-!
# Simultaneous approximation of the normalized Green error

Mollify the test potential itself. The smooth cofactor comes from the
original potential with a vanishing strictly convex perturbation. The
test potential may include a fixed smooth quadratic after mollification.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open MeasureTheory Metric Filter Set InnerProductSpace
open KEBall (E complexCoordinates)
open scoped ContDiff Gradient Topology ComplexOrder Matrix.Norms.Elementwise RealInnerProductSpace
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
open InteriorCMA
open KEBall (dirichletCofactorOfMatrix)
noncomputable section
namespace PDEWeak.Rough
variable {n : ℕ} {o z : ComplexModel n} {u f w : ComplexModel n → ℝ} {B R t S : ℝ}
  {v : ℕ → ComplexModel n → ℝ} {U : ComplexModel n → Herm n}
local notation "X" => ComplexModel n
local notation "e" => complexCoordinates n

theorem BoundedLimit.gradient_coordinates
    (h : BoundedLimit o R (fun j => fderiv ℝ (v j)) (fderiv ℝ u)) :
    BoundedLimit ((e).symm o) R (fun j => ∇ (v j ∘ e)) (∇ (u ∘ e)) := by
  let T := (e).toContinuousLinearEquiv
  let G (d : X →L[ℝ] ℝ) := (toDual ℝ (E n)).symm (d.comp (T : E n →L[ℝ] X))
  have hc : Continuous G :=
    (toDual ℝ (E n)).symm.continuous.comp (continuous_id.clm_comp continuous_const)
  have he (g : X → ℝ) (x : E n) : G (fderiv ℝ g (e x)) = ∇ (g ∘ e) x :=
    congrArg (toDual ℝ (E n)).symm (T.comp_right_fderiv (f := g) (x := x)).symm
  exact (h.coordinates.map hc).congr (fun j x _ => he (v j) x) (fun x _ => he u x)

private theorem shift_hessian (hu : ContDiffAt ℝ 2 u z) (S : ℝ) (p : X) :
    complexHessian (u + fun y => S * ‖y-p‖^2) z =
      complexHessian u z + S • (1 : Herm n) := by
  have he : u + (fun y => S * ‖y-p‖^2) = tilt u p (-S) 0 := by
    funext y
    simp [tilt,dist_eq_norm]
  rw [he,(tilt_hessian hu p (-S) 0).2,neg_smul,sub_neg_eq_add]

/-- Green's identity with bounded cofactor coefficients for a Sobolev
potential with bounded weak complex Hessian. The real Hessian of w
is only assumed square integrable. -/
theorem Approximation.weak_sobolev (h : Approximation o u f B v U (3/2))
    {V : X → Herm n} (hc : Continuous w) (hw : RoughPoisson.W2p o (13/8) w 2)
    (hV : WeakComplexHessian o (13/8) w V)
    (hb : MemLp V ⊤ (volume.restrict (ball o (13/8))))
    (S : ℝ) (p : E n) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) (hi : tsupport ψ ⊆ ball ((e).symm o) (3/2)) :
    (∫ x in ball ((e).symm o) (3/2), ⟪dirichletCofactorOfMatrix (U (e x))
      (∇ (fun z => w (e z) + S * ‖z-p‖^2) x), ∇ ψ x⟫) =
      -∫ x in ball ((e).symm o) (3/2), ψ x *
        ((U (e x)).adjugate * (V (e x) + S • (1 : Herm n))).trace.re := by
  obtain ⟨h₁,h₂⟩ := sobolev_mollification hw hc hV hb
    (by norm_num : (0:ℝ) < 3/2) (by norm_num)
  let q (y : X) := S * ‖y-e p‖^2
  have hq : ContDiff ℝ ∞ q :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  let a (j : ℕ) := approx w j + q
  have ha (j : ℕ) : ContDiff ℝ ∞ (a j) := (Rough.smooth hc j).add hq
  have he : (fun z => w (e z) + S * ‖z-p‖^2) = (w + q) ∘ e := by
    funext z
    simp only [q,Function.comp_apply,Pi.add_apply,← map_sub,LinearIsometryEquiv.norm_map]
  have hg : BoundedLimit o (3/2) (fun j => fderiv ℝ (a j)) (fderiv ℝ (w + q)) := by
    have hq' := (hq.continuous_fderiv (by simp)).continuousOn (s := closedBall o (3/2))
    apply ((h₁.pair (.fixed hq')).map (continuous_fst.add continuous_snd)).congr
    · intro j z _
      exact (fderiv_add ((Rough.smooth hc j).differentiable (by simp) z)
        (hq.differentiable (by simp) z)).symm
    intro z hz
    have hd := hw.regular.contDiffAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by norm_num) hz))
    exact (fderiv_add (hd.differentiableAt one_ne_zero) (hq.differentiable (by simp) z)).symm
  have hH : BoundedLimit ((e).symm o) (3/2)
      (fun j => KEBall.complexHessian (a j ∘ e))
      (fun x => V (e x) + S • (1 : Herm n)) := by
    have hadd : Continuous (fun H : Herm n => H + S • (1 : Herm n)) :=
      continuous_id.add continuous_const
    apply (h₂.map hadd).coordinates.congr
    · intro j x _
      exact ((hessian_coordinates (contDiff_infty.mp (ha j) 2).contDiffAt).trans
        (shift_hessian (two hc j).contDiffAt S (e p))).symm
    exact fun _ _ => rfl
  rw [he]
  exact weak_linearization h.strict_smooth h.strict_positive
    (fun j => ((contDiff_infty.mp (ha j) 2).comp
      (e).toContinuousLinearEquiv.contDiff).contDiffOn)
    h.strict_limit hH hg.gradient_coordinates hψ hs hi

end PDEWeak.Rough
