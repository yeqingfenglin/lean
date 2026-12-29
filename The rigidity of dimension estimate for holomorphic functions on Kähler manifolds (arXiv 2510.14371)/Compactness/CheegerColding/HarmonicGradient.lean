import CheegerColding.HarmonicGradientCutoff
import CheegerColding.HarmonicGradientMaximum

/-!
# Interior gradient estimates for harmonic and Poisson equations

A Bernstein argument on a ball of three quarters of the working radius
gives an interior gradient bound with the expected dependence on the
radius and the Ricci lower bound. No boundary regularity is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric PoincareMT
open scoped Manifold ContDiff Topology

namespace CheegerColding

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

private theorem energy_germ (D : LeviCivitaData g) {u v : X → ℝ} {x : X}
    (h : u =ᶠ[𝓝 x] v) : energy D u =ᶠ[𝓝 x] energy D v := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [energy, LeviCivitaData.gradient, Poincare.mvfderiv_eq_of_eventuallyEq hy]

variable [ConnectedSpace X] [ProperSpace X]

private theorem gradient_bound (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {o : X} {R M : ℝ} (hR : 0 < R) {u : X → ℝ}
    (hs : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u (ball o (4 * R)))
    {c : ℝ} (hh : ∀ y ∈ ball o (4 * R), D.laplacian u y = c)
    (hsign : ∀ y ∈ ball o (4 * R), 0 ≤ u y * c)
    (hb : ∀ y ∈ ball o (4 * R), |u y| ≤ M)
    {x : X} (hx : x ∈ closedBall o (2 * R)) :
    R ^ 4 * energy D u x ≤ weight m R k * M ^ 2 := by
  have hi : closedBall o (3 * R) ⊆ ball o (4 * R) := closedBall_subset_ball (by linarith)
  have he : ContinuousOn (energy D u) (closedBall o (3 * R)) := by
    intro y hy
    obtain ⟨H, hH, he⟩ := Poincare.Manifold.exists_contMDiff_eq_near isOpen_ball hs (hi hy)
    exact ((smooth_energy D hH).continuous.continuousAt.congr_of_eventuallyEq
      (energy_germ D he.symm)).continuousWithinAt
  have hφ : Continuous (cutoff o R) := by unfold cutoff; fun_prop
  have hx' : x ∈ closedBall o (3 * R) :=
    closedBall_subset_closedBall (by linarith : 2 * R ≤ 3 * R) hx
  let A := weight m R k
  have hA : 0 ≤ A := by unfold A weight; positivity
  let f := fun y => cutoff o R y ^ 2 * energy D u y + A * u y ^ 2
  have hf : ContinuousOn f (closedBall o (3 * R)) :=
    ((hφ.pow 2).continuousOn.mul he).add
      (continuousOn_const.mul ((hs.continuousOn.mono hi).pow 2))
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall o (3 * R)).exists_isMaxOn ⟨x, hx'⟩ hf
  have hyzero : cutoff o R y ^ 2 * energy D u y = 0 := by
    by_cases hy' : y ∈ ball o (3 * R)
    · obtain ⟨H, hH, hu⟩ := Poincare.Manifold.exists_contMDiff_eq_near isOpen_ball hs (hi hy)
      obtain ⟨φ, hφs, hφeq, hφp, hφb, hφle, hφg, hφl⟩ :=
        cutoff_support D hm hc hd hk hRic hR hy'
      have hh' : ∀ᶠ z in 𝓝 y, D.laplacian H z = c := by
        filter_upwards [hu.eventuallyEq_nhds, isOpen_ball.mem_nhds (hi hy)] with z hz hz'
        exact (D.laplacian_eq_of_eventuallyEq hz).trans (hh z hz')
      have heq := energy_germ D hu
      have hm' : IsLocalMax (fun z => φ z ^ 2 * energy D H z + A * H z ^ 2) y := by
        filter_upwards [isOpen_ball.mem_nhds hy', hu, heq, hφle] with z hz hu' he' hφ'
        rw [hu', he', hφeq, hu.self_of_nhds, heq.self_of_nhds]
        exact (add_le_add_left (mul_le_mul_of_nonneg_right hφ' (energy_nonneg D u z)) _).trans
          (hmax (ball_subset_closedBall hz))
      have hz := energy_zero_of_localMax D hR hk hRic hH hφs hh'
        (by rw [hu.self_of_nhds]; exact hsign y (hi hy)) hφp.le hφb hφg hφl hm'
      rw [← heq.self_of_nhds, hz, mul_zero]
    · have hd' : dist o y = 3 * R := by
        rw [dist_comm]
        exact (mem_closedBall.mp hy).antisymm (not_lt.mp (fun h => hy' (mem_ball.mpr h)))
      rw [cutoff, hd', max_eq_right (by linarith : 2 * R ≤ 3 * R)]
      ring
  have hxcut : cutoff o R x = R ^ 2 := by
    have hd' : dist o x ≤ 2 * R := by rw [dist_comm]; exact mem_closedBall.mp hx
    simp [cutoff, max_eq_left hd']
  have hmax' : f x ≤ f y := hmax hx'
  unfold f at hmax'
  rw [hyzero, zero_add, hxcut, ← pow_mul, show 2 * 2 = (4 : ℕ) by decide] at hmax'
  refine (le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg (u x)))).trans
    (hmax'.trans (mul_le_mul_of_nonneg_left ?_ hA))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb y (hi hy)) 2

/-- A constant Laplacian and a common sign of the solution and forcing
suffice for the Bernstein estimate. -/
theorem constant_laplacian_gradient_estimate (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {o : X} {R M : ℝ} (hR : 0 < R) {u : X → ℝ}
    (hs : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u (ball o R))
    {c : ℝ} (hh : ∀ y ∈ ball o R, D.laplacian u y = c)
    (hsign : ∀ y ∈ ball o R, 0 ≤ u y * c)
    (hb : ∀ y ∈ ball o R, |u y| ≤ M)
    {x : X} (hx : x ∈ closedBall o (R / 2)) :
    g.inner x (D.gradient u x) (D.gradient u x) ≤
      16 * (4 * m + 24) * (1 / R ^ 2 + k ^ 2) * M ^ 2 := by
  have h₁ : R = 4 * (R / 4) := by ring
  have h₂ : R / 2 = 2 * (R / 4) := by ring
  rw [h₁] at hs hh hsign hb
  rw [h₂] at hx
  have h := gradient_bound D hm hc hd hk hRic (by positivity) hs hh hsign hb hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R / 4) ^ 4)
  refine h.trans ?_
  calc
    _ = (R / 4) ^ 4 * ((4 * m + 24) * (16 / R ^ 2 + k ^ 2) * M ^ 2) := by
      unfold weight
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_assoc (16 : ℝ) (4 * m + 24), mul_left_comm (16 : ℝ) (4 * m + 24)]
      gcongr
      rw [one_div, div_eq_mul_inv]
      linarith only [sq_nonneg k]

/-- Local gradient bound for a bounded harmonic function on an intrinsic
ball under a Ricci lower bound. The metric and all smooth data are local
to the working ball except for completeness and the Ricci bound. -/
theorem harmonic_gradient_estimate (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {o : X} {R M : ℝ} (hR : 0 < R) {u : X → ℝ}
    (hs : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ u (ball o R))
    (hh : ∀ y ∈ ball o R, D.laplacian u y = 0)
    (hb : ∀ y ∈ ball o R, |u y| ≤ M)
    {x : X} (hx : x ∈ closedBall o (R / 2)) :
    g.inner x (D.gradient u x) (D.gradient u x) ≤
      16 * (4 * m + 24) * (1 / R ^ 2 + k ^ 2) * M ^ 2 := by
  exact constant_laplacian_gradient_estimate D hm hc hd hk hRic hR hs hh (by simp) hb hx

end CheegerColding
