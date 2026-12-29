import CheegerColding.ChartLocal
import CheegerColding.FamilyTransverse

/-!
# Full rank at a point with small Gram error
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate RiemannianMetric

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {o p x y : X} {L η : ℝ} {u : Fin (m+1) → X → ℝ}

local notation "E" => EuclideanSpace ℝ (Fin (m+1))

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem scalar_chart_derivative {u : X → ℝ} (h : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) u p)
    (w : E) : mvfderiv (𝓡 (m+1)) u p w =
      fderiv ℝ (u ∘ (chartAt E p).symm) (chartAt E p p) w := by
  rw [mvfderiv,mfderiv,if_pos h,show range (𝓡 (m+1)) = univ from range_id,fderivWithin_univ]
  rfl

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem frameMap_smooth (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) :
    ContMDiff (𝓡 (m+1)) (𝓡 (m+1)) ∞ (frameMap u) := by
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm
  have hs : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,Fin (m+1) → ℝ) ∞
      (fun y i => u i y) := contMDiff_pi_space.mpr hu
  exact T.toContinuousLinearMap.contMDiff.comp hs

theorem frameMap_full_rank (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hg : coordinateGram D u p ≤ 1/2)
    (hl : ∀ i, g.tangentNorm p (D.gradient (u i) p) ≤ L)
    (he : 2*L^2*coordinateGram D u p < 1) :
    Function.Injective (fderiv ℝ (frameMap u ∘ (chartAt E p).symm) (chartAt E p p)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let c := chartAt E p
  let A := fderiv ℝ (frameMap u ∘ c.symm) (c p)
  have hD := (Parity.smooth_in_chart (frameMap_smooth hu)
    (c.map_source (mem_chart_source E p))).differentiableAt (by decide)
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  have hz (i : Fin (m+1)) : mvfderiv (𝓡 (m+1)) (u i) p w = 0 := by
    rw [scalar_chart_derivative ((hu i p).mdifferentiableAt (by simp))]
    let P : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m+1) => ℝ) i
    have hp : HasFDerivAt (u i ∘ c.symm) (P.comp A) (c p) :=
      P.hasFDerivAt.comp (c p) hD.hasFDerivAt
    rw [hp.fderiv]
    change P (A w) = 0
    change A w = 0 at hw
    rw [hw,map_zero]
  have ha := approximate_direction D u hg hl p rfl w
  simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero,
    zero_sub,abs_neg,abs_of_nonneg (sq_nonneg (g.tangentNorm p w))] at ha
  have hn : g.tangentNorm p w = 0 := by
    by_contra h
    exact ha.not_gt (mul_lt_of_lt_one_left (sq_pos_of_ne_zero h) he)
  have hzero (v : TangentSpace (𝓡 (m+1)) p) (h : g.tangentNorm p v = 0) : v = 0 :=
    norm_eq_zero.mp (show ‖v‖ = 0 from h)
  exact hzero w hn

end CheegerColding