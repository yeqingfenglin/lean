import CheegerColding.HarmonicDefect
import CheegerColding.SmoothBallCutoff
import CheegerColding.VolumeGrowth

/-!
# The ball estimate for the squared gradient defect

The outer ball is four units larger so that the cutoff and all of its
derivatives are supported strictly inside the region of harmonicity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

/-- Fixed linear coefficient in the C⁰-to-energy estimate. -/
def defectConstant (m : ℕ) (M : ℝ) : ℝ :=
  (M+1)^2 * ((M+2)*(2*fixedProfile.L)+2*((m:ℝ)*2))

theorem defectConstant_nonneg (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ defectConstant m M := by
  have := fixedProfile.pos
  unfold defectConstant
  positivity

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Extend a local solution to a smooth compactly supported function
without changing its germ anywhere on the inner closed ball. -/
theorem extend_from_ball [ProperSpace X] (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {o : X} {R : ℝ} {u : X → ℝ}
    (hu : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u (ball o (R+5))) :
    ∃ v : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ v ∧ HasCompactSupport v ∧
      ∀ x ∈ closedBall o R, v =ᶠ[𝓝 x] u := by
  obtain ⟨χ,hs,hc,hsub,_,h1,_⟩ := fixedProfile.smooth_cutoff D hd o (R+1)
  refine ⟨fun x => χ x * u x, ?_,hc.mul_right,?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hx' := closedBall_subset_ball (show R+1+3 < R+5 by linarith) (hsub hx)
      exact (hs x).mul (hu.contMDiffAt (isOpen_ball.mem_nhds hx'))
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · intro x hx
    have hx' := closedBall_subset_ball (show R < R+1 by linarith) hx
    filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    simp [h1 y (ball_subset_closedBall hy)]

/-- Local estimate for the energy defect of a smooth compactly supported
extension of a harmonic height. -/
theorem harmonic_defect_ball (D : LeviCivitaData g) (hm : 0 < m)
    (hcomp : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o p : X} {R M ε : ℝ} (hp : R+4 ≤ dist p o) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (hc : HasCompactSupport u)
    (hh : ∀ x ∈ ball o (R+4), D.laplacian u x = 0)
    (he : ∀ x ∈ ball o (R+4), |u x - (dist o p - dist x p)| ≤ ε)
    (hg : ∀ x ∈ ball o (R+4), g.tangentNorm x (D.gradient u x) ≤ M) :
    (∫ x in ball o R, (energy D u x - 1)^2 ∂g.volumeMeasure) ≤
      defectConstant m M * ε * g.volumeMeasure.real (ball o (R+4)) := by
  let _ : ProperSpace X := proper_of_complete hcomp hd
  obtain ⟨χ,hs,hcχ,hsub,hq,h1,hL⟩ := fixedProfile.smooth_cutoff D hd o R
  have hsub' := hsub.trans (closedBall_subset_ball (show R+3 < R+4 by linarith))
  have ha (x : X) (hx : x ∈ tsupport χ) : 1 ≤ (g.edist p x).toReal := by
    rw [← hd]
    linarith only [dist_triangle p x o, hp,mem_closedBall.mp (hsub hx)]
  have hw (x : X) (hx : x ∈ tsupport χ) : |u x + (g.edist p x).toReal - dist o p| ≤ ε := by
    rw [← hd,dist_comm p x,show u x + dist x p - dist o p = u x - (dist o p - dist x p) by ring]
    exact he x (hsub' hx)
  have h := harmonic_defect_weighted D hm hcomp hk zero_lt_one hRic p (dist o p) ε hu hc
    hs hcχ (fun x => (hq x).1) (fun x => (hq x).2) (fun x hx => hh x (hsub' hx))
    ha hw (fun x hx => hg x (hsub' hx)) (fun x _ => hL x)
  let F x := χ x * (energy D u x - 1)^2
  have hI : Integrable F g.volumeMeasure :=
    (hs.continuous.mul (((smooth_energy D hu).continuous.sub continuous_const).pow 2
      )).integrable_of_hasCompactSupport hcχ.mul_right
  calc
    _ = ∫ x in ball o R, F x ∂g.volumeMeasure := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      simp only [F,h1 x (ball_subset_closedBall hx),one_mul]
    _ ≤ ∫ x, F x ∂g.volumeMeasure :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun x => mul_nonneg (hq x).1 (sq_nonneg _)) hI
    _ ≤ _ := h.trans (by
      have := fixedProfile.pos
      have hvol := measureReal_mono (μ := g.volumeMeasure) hsub'
        measure_ball_lt_top.ne
      unfold defectConstant
      have hcurv : (1:ℝ)⁻¹+k ≤ 2 := by rw [inv_one]; linarith
      gcongr)

end CheegerColding
