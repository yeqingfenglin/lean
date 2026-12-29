import CheegerColding.BochnerAlgebra
import CheegerColding.HarmonicDefectBall

/-!
# Weak comparison on the radial transition annulus

The test is the negative derivative of a distance cutoff times the
regularized negative part of E−1. It vanishes near the center. The
second derivative bound has precisely the one sign needed here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.CutoffProfile

open Metric GradientEstimate

/-- Negative derivative of the decreasing profile. -/
def fall (P : CutoffProfile) (R t : ℝ) : ℝ := -deriv (P.shift R) t

variable (P : CutoffProfile)

theorem fall_smooth (R : ℝ) : ContDiff ℝ ∞ (P.fall R) :=
  ((P.shift_smooth R).deriv' (n := ∞)).neg

theorem fall_bounds (R t : ℝ) : 0 ≤ P.fall R t ∧ P.fall R t ≤ P.L := by
  unfold fall
  rw [P.deriv_shift]
  exact ⟨neg_nonneg.mpr (P.slope _).2,neg_le.mp (P.slope _).1⟩

theorem fall_deriv_le (R t : ℝ) : deriv (P.fall R) t ≤ P.L := by
  have h := (((P.smooth.deriv' (n := ∞)).differentiable (by simp) (t-R)).hasDerivAt.comp t
    ((hasDerivAt_id' t).sub_const R)).neg
  have he : P.fall R = fun t => -deriv P.φ (t-R) := by
    ext s
    simp [fall,deriv_shift]
  rw [he]
  have eq : deriv (fun t => -deriv P.φ (t-R)) t = -deriv (deriv P.φ) (t-R) := by
    simpa only [mul_one] using! h.deriv
  rw [eq]
  exact neg_le.mp (P.second _)

theorem fall_zero {R t : ℝ} (ht : t < R+1 ∨ R+2 < t) : P.fall R t = 0 := by
  simp [fall,P.deriv_shift_eq_zero R t ht]

theorem fall_deriv_zero {R t : ℝ} (ht : R+2 < t) : deriv (P.fall R) t = 0 := by
  have he : P.fall R =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds ht] with s hs using P.fall_zero (.inr hs)
  rw [he.deriv_eq]
  simp

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

def annulusTest (D : LeviCivitaData g) (o : X) (R δ C : ℝ) (E : X → ℝ) (x : X) : ℝ :=
  let r := (g.edist o x).toReal
  let n := posDefect δ (E x) - (E x-1)
  let b := P.fall R r
  let v := radialPair D o E x
  deriv (P.fall R) r * n + b * (deriv (posDefect δ) (E x)*v-v) + C*(b*n)

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem annulusTest_zero (D : LeviCivitaData g) (o : X) (R δ C : ℝ) (E : X → ℝ)
    (x : X) (hx : R+2 < (g.edist o x).toReal) : P.annulusTest D o R δ C E x = 0 := by
  simp only [annulusTest,P.fall_deriv_zero hx,P.fall_zero (.inr hx),zero_mul,add_zero,mul_zero]

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem annulusTest_ray (D : LeviCivitaData g) (o : X) {R δ : ℝ} (C : ℝ)
    (hR : 0 ≤ R) (hδ : 0 < δ) {E : X → ℝ}
    (hE : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ E) :
    RayTest D o 1 C (P.annulusTest D o R δ C E) := by
  intro r γ W hW hd hjet
  obtain ⟨a,hs,ha,had⟩ := hjet E hE
  have hpos := smooth_posDefect hδ
  refine ⟨fun t => P.fall R t * (posDefect δ (a t) - (a t-1)),?_,?_,?_⟩
  · exact ((P.fall_smooth R).mul ((hpos.comp hs).sub (hs.sub contDiff_const))).of_le
      (by norm_num)
  · intro t _ _
    refine ⟨mul_nonneg (P.fall_bounds R t).1 (posDefect_data hδ (a t)).2.2.1,?_⟩
    intro h
    by_contra! ht
    exact h (by dsimp only; rw [P.fall_zero (Or.inl (show t < R+1 by linarith)),zero_mul])
  · intro t ht
    have h1 := ((hpos.differentiable (by simp) (a t)).hasDerivAt.comp t (had t ht)).sub
      ((had t ht).sub_const 1)
    have h2 := ((P.fall_smooth R).differentiable (by simp) t).hasDerivAt.mul h1
    change HasDerivAt (fun t => P.fall R t * (posDefect δ (a t) - (a t-1))) _ t at h2
    dsimp only [annulusTest]
    rw [h2.deriv,hd t ht]
    simp only [Pi.sub_apply,Function.comp_apply,ha t (hW ht)]

theorem annulusTest_integrable (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hc : MetricComplete g)
    (o : X) (R C : ℝ) {δ : ℝ} (hδ : 0 < δ) {E : X → ℝ}
    (hE : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ E) (hEc : HasCompactSupport E) :
    Integrable (P.annulusTest D o R δ C E) g.volumeMeasure ∧
      HasCompactSupport (P.annulusTest D o R δ C E) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let S := closedBall o (R+2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hsub : Function.support (P.annulusTest D o R δ C E) ⊆ S := by
    intro x hx
    by_contra h
    apply hx
    apply P.annulusTest_zero
    rw [← hd,dist_comm]
    exact not_le.mp h
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsub).mp ?_,
    HasCompactSupport.of_support_subset_isCompact hS hsub⟩
  have hI : IntegrableOn (radialPair D o E) S g.volumeMeasure :=
    (D.integral_distance_mul_laplacian o hE hEc).1.integrableOn
  have hd' := g.continuous_toReal_edist o
  have hb := (P.fall_smooth R).continuous.comp hd'
  have hb' := ((P.fall_smooth R).deriv' (n := ∞)).continuous.comp hd'
  have hp := (smooth_posDefect hδ).continuous.comp hE.continuous
  have hn := hp.sub (hE.continuous.sub (continuous_const (y := (1:ℝ))))
  have hl := ((smooth_posDefect hδ).deriv' (n := ∞)).continuous.comp hE.continuous
  exact IntegrableOn.add (IntegrableOn.add
    ((hb'.mul hn).continuousOn.integrableOn_compact hS)
    (IntegrableOn.continuousOn_mul hb.continuousOn
      ((IntegrableOn.continuousOn_mul hl.continuousOn hI hS).sub hI) hS))
    ((continuous_const.mul (hb.mul hn)).continuousOn.integrableOn_compact hS)

end CheegerColding.CutoffProfile
