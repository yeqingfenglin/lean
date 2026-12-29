import CheegerColding.SmoothTruncation
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence.Regularity
import CheegerColding.TorsionBounds

/-!
# A smooth compactly supported torsion test

The derivative of the truncation lies in the unit interval and its
second derivative is nonnegative. Thus the global lower bound for
the Laplacian survives the truncation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {Ω : Set X} {w : X → ℝ}

theorem slope_monotone {a : ℝ} (ha : 0 < a) : Monotone (truncationSlope a) :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) ha.le)

omit [ConnectedSpace X] in
theorem truncated_torsion (D : LeviCivitaData g)
    (hΩ : IsOpen Ω) (hw : Continuous w) (hs : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ w Ω)
    (hl : ∀ y ∈ Ω, D.laplacian w y = -((m:ℝ)+1)) (hz : ∀ y ∉ Ω, w y = 0)
    {a : ℝ} (ha : 0 < a) :
    let F := smoothTruncation a ∘ w
    ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F ∧ tsupport F ⊆ Ω ∧
      (∀ x, -((m:ℝ)+1) ≤ D.laplacian F x) ∧
      ∀ x, 2*a < w x → D.laplacian F x = -((m:ℝ)+1) := by
  let F := smoothTruncation a ∘ w
  have hsub : tsupport F ⊆ Ω := by
    intro x hx
    by_contra h
    refine (show x ∉ tsupport F from ?_) hx
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hw.continuousAt.eventually (gt_mem_nhds (by rw [hz x h]; exact ha :
      w x < a))] with z hz'
    exact smoothTruncation_zero ha hz'.le
  have hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F := by
    apply contMDiff_of_tsupport
    intro x hx
    exact (smoothTruncation_smooth a).contMDiff.contMDiffAt.comp x
      (hs.contMDiffAt (hΩ.mem_nhds (hsub hx)))
  have hcomp (x : X) (hx : x ∈ Ω) :
      ∃ Q : ℝ, 0 ≤ Q ∧ D.laplacian F x =
        deriv (truncationSlope a) (w x) * Q + truncationSlope a (w x) * (-((m:ℝ)+1)) := by
    obtain ⟨H,hH,he⟩ := Poincare.Manifold.exists_contMDiff_eq_near hΩ hs hx
    have he' : (smoothTruncation a ∘ H) =ᶠ[𝓝 x] F :=
      he.mono fun _ h => congrArg (smoothTruncation a) h
    refine ⟨g.inner x (D.gradient H x) (D.gradient H x),?_,?_⟩
    · let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact real_inner_self_nonneg (x := D.gradient H x)
    · rw [← D.laplacian_eq_of_eventuallyEq he',D.laplacian_comp hH (smoothTruncation_smooth a),
        deriv_smoothTruncation,he.self_of_nhds,D.laplacian_eq_of_eventuallyEq he,hl x hx,add_comm]
  refine ⟨hF,hsub,fun x => ?_,fun x hx => ?_⟩
  · by_cases hx : x ∈ Ω
    · obtain ⟨Q,hQ,he⟩ := hcomp x hx
      rw [he]
      linarith only [mul_nonneg ((slope_monotone ha).deriv_nonneg (x := w x)) hQ,
        mul_le_mul_of_nonneg_right (truncationSlope_range a (w x)).2
          (show 0 ≤ (m:ℝ)+1 by positivity)]
    · have he : D.laplacian F x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hsub (D.tsupport_laplacian_subset F h))
      rw [he]
      exact neg_nonpos.mpr (by positivity)
  · have hx' : x ∈ Ω := by
      by_contra h
      rw [hz x h] at hx
      linarith
    obtain ⟨Q,_,he⟩ := hcomp x hx'
    have hd : truncationSlope a =ᶠ[𝓝 (w x)] fun _ => (1:ℝ) :=
      (lt_mem_nhds hx : ∀ᶠ r in 𝓝 (w x), 2*a < r).mono fun _ hr => truncationSlope_one ha hr.le
    change D.laplacian F x = _
    rw [he,hd.deriv_eq,hd.self_of_nhds]
    simp

end CheegerColding
