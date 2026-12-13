import PDEWeak.DiscGradient
import KEBall.DirichletLocalHolder
import KEBall.DirichletLocalHessianLimit
import KEBall.DirichletPoissonScaledGradientHolder
import KEBall.DirichletPoissonLocalSchauder

/-!
# Interior Schauder regularity on the disc

A Lipschitz bound on the signed source, combined with the interior
Poisson gradient modulus, supplies all three Hölder bounds for the
local Schauder estimate. The interpolation argument follows KE-ball's
MoserTrudingerGibbsInteriorHessian (Apache 2.0).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1100000

open Filter InnerProductSpace Metric Set KEBall DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Laplacian NNReal Topology

namespace PDEWeak

private theorem disc_tail_bound {v : ℕ → E 1 → ℝ} {w : E 1 → ℝ}
    (hw : ContinuousOn w (closedUnitBall 1))
    (hV : TendstoUniformlyOn v w atTop (closedUnitBall 1)) :
    ∃ A : ℝ≥0, ∀ᶠ j in atTop, ∀ x ∈ closedUnitBall 1, ‖v j x‖ ≤ A := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E 1) 1).exists_bound_of_continuousOn hw
  refine ⟨(B + 1).toNNReal, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hV 1 zero_lt_one] with j hj x hx
  have hd := hj x hx
  rw [dist_comm, dist_eq_norm] at hd
  exact le_trans (by linarith [norm_le_norm_sub_add (v j x) (w x), hB x hx] :
    ‖v j x‖ ≤ B + 1) (Real.le_coe_toNNReal _)

/-- Smoothness of the Euclidean Laplacian on the disc model. -/
theorem disc_laplacian_smooth {u : E 1 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (Δ u) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin (2 * 1)) ℝ)]
  apply ContDiff.sum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ((((hu.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).clm_apply contDiff_const).clm_apply contDiff_const)

private theorem disc_half_holder {u : E 1 → ℝ} (hu : ContDiff ℝ ∞ u)
    {p : E 1} {r : ℝ} {A G : ℝ≥0}
    (ha : ∀ x ∈ closedBall p r, ‖u x‖ ≤ A)
    (hg : ∀ x ∈ closedBall p r, ‖fderiv ℝ u x‖ ≤ G) :
    HolderOnWith (max (2 * A) G) (1 / 2) u (closedBall p r) := by
  have hl : LipschitzOnWith G u (closedBall p r) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) _ _ (convex_closedBall p r)
    · exact fun x _ => hu.differentiable (by simp) x
    · intro x hx
      exact_mod_cast hg x hx
  have hz : HolderOnWith (2 * A) 0 u (closedBall p r) :=
    HolderWith.restrict_iff.mp (holderWith_zero_of_norm_le (fun x : ↥(closedBall p r) => ha x x.property))
  exact hz.of_le_of_le hl.holderOnWith (by positivity) (by norm_num)

/-- Local bounds with one common exponent for the entire approximating family. -/
private theorem disc_hessian_holder {u : ℕ → E 1 → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (u j))
    {A G L D : ℝ≥0} (hA : ∀ j x, x ∈ unitBall 1 → ‖u j x‖ ≤ A)
    (hG : ∀ j x, x ∈ unitBall 1 → ‖fderiv ℝ (u j) x‖ ≤ G)
    (hL : ∀ j x, x ∈ unitBall 1 → ‖Δ (u j) x‖ ≤ L)
    (hD : ∀ j x, x ∈ unitBall 1 → ‖fderiv ℝ (Δ (u j)) x‖ ≤ D)
    (p : E 1) (hp : p ∈ unitBall 1) :
    ∃ r : ℝ, 0 < r ∧ closedBall p r ⊆ unitBall 1 ∧ ∃ K : ℝ≥0, ∀ j,
      (∀ x ∈ closedBall p r, ‖fderiv ℝ (fderiv ℝ (u j)) x‖ ≤ K) ∧
      HolderOnWith K (1 / 2) (fderiv ℝ (fderiv ℝ (u j))) (closedBall p r) := by
  have hpN : ‖p‖ < 1 := mem_ball_zero_iff.mp hp
  let R := (1 - ‖p‖) / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := by dsimp [R]; linarith [norm_nonneg p]
  have hBall : closedBall p R ⊆ unitBall 1 := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    have hdist : ‖x - p‖ ≤ R := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
    dsimp [R] at hdist
    linarith [norm_le_norm_sub_add x p]
  have hSub : closedBall p (R / 4) ⊆ unitBall 1 :=
    (closedBall_subset_closedBall (by linarith : R / 4 ≤ R)).trans hBall
  have hSubHalf : closedBall p (R / 4) ⊆ ball p (R / 2) := closedBall_subset_ball (by linarith)
  obtain ⟨C, hC, hGrad⟩ := exists_local_poisson_scaled_gradient_holder_constant (V := E 1)
  let KG : ℝ≥0 := ⟨C * ((G : ℝ) + L) / Real.sqrt R, by positivity⟩
  have hGH (j : ℕ) : HolderOnWith KG (1 / 2) (fderiv ℝ (u j)) (closedBall p (R / 4)) := by
    have h : HolderOnWith KG ⟨1 / 2, by norm_num⟩ (fderiv ℝ (u j)) (closedBall p (R / 4)) := by
      apply dirichlet_holderOnWith_of_norm_bound
      intro x hx y hy
      rw [← Real.sqrt_eq_rpow]
      exact hGrad (u j) (hu j) p R G L hR hR1 G.coe_nonneg L.coe_nonneg
        (fun z hz => hG j z (hBall hz)) (fun z hz => hL j z (hBall hz))
        x (hSubHalf hx) y (hSubHalf hy)
    exact h
  obtain ⟨K, hS⟩ := exists_uniform_local_poisson_hessian_holder (n := 1) zero_lt_one
    p (by positivity : 0 < R / 4) (1 / 2) A G L (max (2 * A) G) KG (max (2 * L) D)
    (by positivity) (by norm_num)
  have hs : closedBall p (R / 16) ⊆ ball p (R / 4 / 2) := closedBall_subset_ball (by linarith)
  refine ⟨R / 16, by positivity, (closedBall_subset_closedBall (by linarith : R / 16 ≤ R)).trans
    hBall, K, ?_⟩
  intro j
  have ha (x : E 1) (hx : x ∈ closedBall p (R / 4)) := hA j x (hSub hx)
  have hg (x : E 1) (hx : x ∈ closedBall p (R / 4)) := hG j x (hSub hx)
  have hl (x : E 1) (hx : x ∈ closedBall p (R / 4)) := hL j x (hSub hx)
  have h := hS (u j) (hu j) ha hg hl (disc_half_holder (hu j) ha hg) (hGH j)
    (disc_half_holder (disc_laplacian_smooth (hu j)) hl (fun x hx => hD j x (hSub hx)))
  exact ⟨fun x hx => h.1 x (hs hx), h.2.mono hs⟩

/-- Locally Hölder second derivatives in the disc follow from a uniform
gradient bound on the Poisson sources. -/
theorem disc_two {u : ℕ → E 1 → ℝ} {w f : E 1 → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hz : ∀ j x, x ∈ unitSphere 1 → u j x = 0)
    (hw : ContinuousOn w (closedUnitBall 1)) (hf : ContinuousOn f (closedUnitBall 1))
    (hU : TendstoUniformlyOn u w atTop (closedUnitBall 1))
    (hF : TendstoUniformlyOn (fun j => Δ (u j)) f atTop (closedUnitBall 1))
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ j x, x ∈ unitBall 1 → ‖fderiv ℝ (Δ (u j)) x‖ ≤ G) :
    ContDiffOn ℝ 2 w (unitBall 1) ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∀ x ∈ unitBall 1, HasDirichletHolderAt 2 α w x := by
  have hDU := (disc_one hu hz hw hf hU hF).2
  obtain ⟨A, hA⟩ := disc_tail_bound hw hU
  obtain ⟨L, hL⟩ := disc_tail_bound hf hF
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hA.and hL)
  obtain ⟨C, hC, hGrad⟩ := disc_gradient_estimate
  let v (j : ℕ) := u (j + N)
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) := hu (j + N)
  have hvA (j : ℕ) (x : E 1) (hx : x ∈ unitBall 1) : ‖v j x‖ ≤ A :=
    (hN (j + N) (by omega)).1 x (ball_subset_closedBall hx)
  have hvL (j : ℕ) (x : E 1) (hx : x ∈ unitBall 1) : ‖Δ (v j) x‖ ≤ L :=
    (hN (j + N) (by omega)).2 x (ball_subset_closedBall hx)
  have hvG (j : ℕ) (x : E 1) (hx : x ∈ unitBall 1) : ‖fderiv ℝ (v j) x‖ ≤ C * L :=
    hGrad (v j) (hv j) (hz (j + N)) L L.coe_nonneg (hvL j) x (ball_subset_closedBall hx)
  have hV : TendstoUniformlyOn v w atTop (closedUnitBall 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    exact fun ε hε => (tendsto_add_atTop_nat N).eventually (hU ε hε)
  have hDV : TendstoUniformlyOn (fun j => fderiv ℝ (v j)) (fderivWithin ℝ w (closedUnitBall 1))
      atTop (closedUnitBall 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hDU ⊢
    exact fun ε hε => (tendsto_add_atTop_nat N).eventually (hDU ε hε)
  have hHolder (p : E 1) (hp : p ∈ unitBall 1) : HasDirichletHolderAt 2 (1 / 2) w p := by
    obtain ⟨r, hr, hSub, K, hK⟩ := disc_hessian_holder hv (G := ⟨C * L, by positivity⟩)
      (D := ⟨G, hG⟩) hvA hvG hvL (fun j => hg (j + N)) p hp
    have hSubC := hSub.trans ball_subset_closedBall
    obtain ⟨hw2, hMod, _⟩ := local_C2_of_uniform_firstJet_and_hessian_holder hv
      (by positivity : (0 : ℝ≥0) < 1 / 2) (hV.mono hSubC) (hDV.mono hSubC)
      (fun j => (hK j).1) (fun j => (hK j).2)
    exact ⟨r, hr, hw2, K, dirichlet_holderOn_iterated_two_iff.mpr hMod⟩
  exact ⟨fun p hp => (hHolder p hp).contDiffAt.contDiffWithinAt,
    1 / 2, by positivity, by norm_num, hHolder⟩

end PDEWeak
