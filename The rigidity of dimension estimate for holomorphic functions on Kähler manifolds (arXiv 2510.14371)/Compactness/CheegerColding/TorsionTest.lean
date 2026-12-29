import CheegerColding.TruncatedTorsion
import CheegerColding.PoissonDirichlet
import CheegerColding.HarmonicGradient
import CheegerColding.AnnularComparison

/-!
# Compactly supported approximations to a quadratic on a ball

The Dirichlet domain may have an arbitrarily thin transition region.
The truncation makes extension by zero smooth while preserving the
equation throughout the half ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

/-- A smooth compactly supported torsion test on a ball. -/
structure TorsionTest (D : LeviCivitaData g) (o : X) (R ε : ℝ) (F : X → ℝ) : Prop where
  smooth : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F
  compact : HasCompactSupport F
  support : tsupport F ⊆ ball o R
  bounds : ∀ x, 0 ≤ F x ∧ F x ≤ torsionBound m R
  lower : ∀ x, (R^2 - (dist o x)^2)/2 - ε ≤ F x
  laplace : ∀ x, -((m:ℝ)+1) ≤ D.laplacian F x
  interior : ∀ x ∈ ball o (R/2), D.laplacian F x = -((m:ℝ)+1)

theorem exists_torsion_test (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o p : X} {R a ε : ℝ} (hR : 0 < R) (hp : 3*R ≤ dist p o)
    (ha : 0 < a) (ha' : 2*a ≤ R)
    (hloss : torsionLoss m R k a + 2*a ≤ ε) (he : ε < R^2/4) :
    ∃ F : X → ℝ, TorsionTest D o R ε F := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hne : ball o R ≠ univ := by
    intro h
    have h' : p ∈ ball o R := h.symm ▸ mem_univ p
    linarith only [mem_ball.mp h',hp,hR]
  obtain ⟨Ω,⟨S⟩,hin,hout⟩ := exists_smooth_domain_between (m := m)
    (isCompact_closedBall o (R-a)) (intrinsic_closedBall_connected hc hd o (by linarith))
    isOpen_ball (closedBall_subset_ball (by linarith : R-a < R)) hne
  have hproper : (closure Ω)ᶜ.Nonempty :=
    ⟨p,fun h => (not_lt.mpr (by linarith : R ≤ dist p o)) (mem_ball.mp (hout h))⟩
  obtain ⟨w,hw,hs,hl,hz⟩ := exists_zero_boundary_constant D S hproper ((m:ℝ)+1)
  obtain ⟨hb,hlo⟩ := torsion_bounds D hm hc hd hk hk' hRic hR hp ha ha' S.isOpen
    S.isCompact_closure hin hout hw hs hl hz
  obtain ⟨hF,hsub,hΔ,hi⟩ := truncated_torsion D S.isOpen hw hs hl hz ha
  let F := smoothTruncation a ∘ w
  have hFc : HasCompactSupport F := S.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans subset_closure)
  refine ⟨F,hF,hFc,hsub.trans (subset_closure.trans hout),fun x =>
    ⟨smoothTruncation_nonneg ha _,(smoothTruncation_le ha (hb x).1).trans (hb x).2⟩,?_,hΔ,?_⟩
  · intro x
    apply le_trans _ (smoothTruncation_lower ha (w x))
    linarith only [hlo x,hloss]
  · intro x hx
    apply hi x
    have hd' : dist o x < R/2 := by rwa [dist_comm,← mem_ball]
    have hsq := pow_le_pow_left₀ dist_nonneg hd'.le 2
    linarith only [hsq,hlo x,hloss,he,sq_nonneg R]

def torsionEnergyBound (m : ℕ) (R : ℝ) : ℝ :=
  16 * (4 * m + 24) * (1 / (R/2) ^ 2 + 1) * (torsionBound m R)^2

theorem TorsionTest.energy_le {D : LeviCivitaData g} {o : X} {R ε : ℝ} {F : X → ℝ}
    (h : TorsionTest D o R ε F) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v) (hR : 0 < R)
    {x : X} (hx : x ∈ closedBall o (R/4)) : energy D F x ≤ torsionEnergyBound m R := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let M := torsionBound m R
  let u := fun y => -M + F y
  have hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u := contMDiff_const.add h.smooth
  have hl (y : X) (hy : y ∈ ball o (R/2)) : D.laplacian u y = -((m:ℝ)+1) := by
    unfold u
    rw [D.laplacian_const_add_at (h.smooth y),h.interior y hy]
  have hneg (y : X) : u y ≤ 0 := by unfold u M; linarith only [(h.bounds y).2]
  have hbound (y : X) : |u y| ≤ M := by
    rw [abs_of_nonpos (hneg _)]
    unfold u
    linarith only [(h.bounds y).1]
  have hest := constant_laplacian_gradient_estimate D hm hc hd hk hRic (half_pos hR)
    hu.contMDiffOn hl (fun y _ => mul_nonneg_of_nonpos_of_nonpos (hneg y)
      (neg_nonpos.mpr (by positivity))) (fun y _ => hbound y) (x := x)
    (by rwa [show R/2/2 = R/4 by ring])
  unfold u at hest
  rw [D.gradient_const_add_at ((h.smooth x).mdifferentiableAt (by simp))] at hest
  refine hest.trans ?_
  unfold torsionEnergyBound
  have hk2 : k^2 ≤ 1 := by simpa using pow_le_pow_left₀ hk hk' 2
  gcongr

end CheegerColding
