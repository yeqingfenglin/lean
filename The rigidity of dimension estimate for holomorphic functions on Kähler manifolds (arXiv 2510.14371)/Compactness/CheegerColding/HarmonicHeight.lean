import CheegerColding.Excess
import CheegerColding.HarmonicHeightBarrier

/-!
# Uniform approximation of a distance height by its harmonic replacement

On any open subset of the working ball, compare a harmonic function with
the two pole distances. The opposite pole gives the reverse inequality
with an error controlled by the triangle excess at the evaluation point.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric PoincareMT Real
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

/-- Dimension constant in the harmonic replacement estimate. -/
def heightConstant (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 2) * exp (4 * (2 * (m : ℝ) + 2))

theorem heightConstant_pos (m : ℕ) : 0 < heightConstant m := by
  unfold heightConstant
  positivity

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

private theorem compare_height (D : LeviCivitaData g)
    {U : Set X} (hU : IsOpen U) (hc : IsCompact (closure U))
    {h φ b : X → ℝ} {A B C : ℝ}
    (hcont : ContinuousOn h (closure U)) (hsm : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ h U)
    (hhar : ∀ y ∈ U, D.laplacian h y = 0)
    (hφ : Continuous φ) (hb : Continuous b)
    (hbound : ∀ y, 0 ≤ b y ∧ b y ≤ B)
    (hupper : ∀ y ∈ U, ∃ F : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F y = φ y ∧ (∀ᶠ z in 𝓝 y, φ z ≤ F z) ∧ D.laplacian F y < A)
    (hlower : ∀ y ∈ U, ∃ G : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ G ∧
      G y = b y ∧ (∀ᶠ z in 𝓝 y, G z ≤ b z) ∧ A ≤ D.laplacian G y)
    (hbd : ∀ y ∈ frontier U, h y - φ y ≤ C)
    {x : X} (hx : x ∈ closure U) : h x - φ x ≤ C + B := by
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn ⟨x, hx⟩
    ((hcont.sub hφ.continuousOn).add hb.continuousOn)
  have hfr : y ∈ frontier U := by
    rw [frontier, hU.interior_eq]
    refine ⟨hy, ?_⟩
    intro hyU
    obtain ⟨H, hH, he⟩ := Poincare.Manifold.exists_contMDiff_eq_near hU hsm hyU
    obtain ⟨F, hF, hf, hf', hfl⟩ := hupper y hyU
    obtain ⟨G, hG, hg, hg', hgl⟩ := hlower y hyU
    have hlocal : IsLocalMax (fun z => H z - F z + G z) y := by
      filter_upwards [hU.mem_nhds hyU, he, hf', hg'] with z hz hzH hzF hzG
      rw [hzH, he.self_of_nhds, hf, hg]
      exact (add_le_add (sub_le_sub_left hzF _) hzG).trans (hmax (subset_closure hz))
    have hl := D.laplacian_nonpos_of_isLocalMax ((hH.sub hF).add hG) hlocal
    rw [Pi.add_def, D.laplacian_add (hH.sub hF) hG, D.laplacian_sub hH hF,
      D.laplacian_eq_of_eventuallyEq he, hhar y hyU] at hl
    linarith only [hl, hfl, hgl]
  exact (le_add_of_nonneg_right (hbound x).1).trans
    ((hmax hx).trans (add_le_add (hbd y hfr) (hbound y).2))

private theorem harmonic_opposite (D : LeviCivitaData g) {h : X → ℝ} {U : Set X}
    (hhar : ∀ y ∈ U, D.laplacian h y = 0) :
    ∀ y ∈ U, D.laplacian (fun z => -h z) y = 0 := by
  intro y hy
  rw [show (fun z => -h z) = fun z => (-1 : ℝ) * h z by ext; simp,
    D.laplacian_const_mul, hhar y hy, mul_zero]

variable [ConnectedSpace X]

private theorem distance_upper_test (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {p o : X} {R L : ℝ} (hR : 0 < R) (hL : 4 * R ≤ L) (hp : L ≤ dist p o)
    {x : X} (hx : x ∈ ball o R) :
    ∃ F : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F x = dist p x ∧ (∀ᶠ z in 𝓝 x, dist p z ≤ F z) ∧
      D.laplacian F x < (2 * (m : ℝ) + 2) * (1 / L + k) := by
  have hL0 : 0 < L := by linarith only [hR, hL]
  have hr : L / 2 ≤ dist p x := by
    linarith only [dist_triangle p x o, hp, mem_ball.mp hx, hL, hR]
  obtain ⟨F, hF, hf, he, _, hl⟩ := distance_support D hm hc hd hk hRic p x
    (dist_pos.mp ((half_pos hL0).trans_le hr)) (by positivity : 0 < 1 / L)
  refine ⟨F, hF, hf, he, hl.trans_lt ?_⟩
  have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (half_pos hL0) hr
  rw [show (m : ℝ) / (L / 2) = 2 * (m : ℝ) * (1 / L) by ring] at hh
  linarith only [hh, show 0 < 1 / L by positivity, hk,
    show 0 ≤ (m : ℝ) * k by positivity]

variable [ProperSpace X]

/-- An error in the boundary data enters the height estimate additively.
This permits smooth approximations of Lipschitz boundary values. No regularity of the frontier is
required. -/
theorem harmonic_height_estimate_approx (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {p q o : X} {R L : ℝ} (hR : 0 < R) (hL : 4 * R ≤ L)
    (hp : L ≤ dist p o) (hq : L ≤ dist q o) (hsmall : k * R ≤ 1)
    {U : Set X} (hU : IsOpen U) (hsub : U ⊆ ball o R)
    {h : X → ℝ} (hcont : ContinuousOn h (closure U))
    (hsm : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ h U)
    (hhar : ∀ y ∈ U, D.laplacian h y = 0)
    {τ : ℝ} (hbd : ∀ y ∈ frontier U, |h y - (dist p y - dist p o)| ≤ τ)
    {x : X} (hx : x ∈ closure U) :
    |h x - (dist p x - dist p o)| ≤
      τ + excess p q x + heightConstant m * R ^ 2 * (1 / L + k) := by
  have hK : IsCompact (closure U) := (isCompact_closedBall o R).of_isClosed_subset
    isClosed_closure (closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall)
  let t := 2 * (m : ℝ) + 2
  let A := t * (1 / L + k)
  have hL0 : 0 < L := by linarith only [hL, hR]
  have hA : 0 < A := by unfold A t; positivity
  have ht : (m : ℝ) + m * k * R + 2 ≤ t := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨b, hb, hbnd, hlower⟩ := exists_height_barrier D hm hc hd hk hRic hR
    (by linarith only [hR, hL, hp] : 3 * R ≤ dist p o) hA ht
  have hl := fun y (hy : y ∈ U) => hlower y (hsub hy)
  have h₁ := compare_height D hU hK hcont hsm hhar
    (show Continuous (fun y => dist p y) from continuous_const.dist continuous_id) hb hbnd
    (fun y hy => distance_upper_test D hm hc hd hk hRic hR hL hp (hsub hy)) hl
    (C := -dist p o + τ) (by intro y hy; linarith only [(abs_le.mp (hbd y hy)).2]) hx
  have h₂ := compare_height D hU hK hcont.neg hsm.neg (harmonic_opposite D hhar)
    (show Continuous (fun y => dist q y) from continuous_const.dist continuous_id) hb hbnd
    (fun y hy => distance_upper_test D hm hc hd hk hRic hR hL hq (hsub hy)) hl
    (C := dist p o - dist p q + τ) (by
      intro y hy
      change -h y - dist q y ≤ _
      linarith only [(abs_le.mp (hbd y hy)).1, dist_triangle p y q, dist_comm y q]) hx
  have heq : heightConstant m * R ^ 2 * (1 / L + k) =
      A * R ^ 2 * exp (4 * t) := by unfold heightConstant A t; ring
  rw [heq, abs_le]
  constructor
  · unfold excess
    rw [Pi.neg_apply] at h₂
    linarith only [h₂]
  · linarith only [h₁, excess_nonneg p q x]

/-- If a harmonic function agrees with the normalized distance height on
the boundary, its error on the closure is controlled by the pointwise
excess and the Ricci and distance scales. No regularity of the frontier is
required. -/
theorem harmonic_height_estimate (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {p q o : X} {R L : ℝ} (hR : 0 < R) (hL : 4 * R ≤ L)
    (hp : L ≤ dist p o) (hq : L ≤ dist q o) (hsmall : k * R ≤ 1)
    {U : Set X} (hU : IsOpen U) (hsub : U ⊆ ball o R)
    {h : X → ℝ} (hcont : ContinuousOn h (closure U))
    (hsm : ContMDiffOn (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ h U)
    (hhar : ∀ y ∈ U, D.laplacian h y = 0)
    (hbd : ∀ y ∈ frontier U, h y = dist p y - dist p o)
    {x : X} (hx : x ∈ closure U) :
    |h x - (dist p x - dist p o)| ≤
      excess p q x + heightConstant m * R ^ 2 * (1 / L + k) := by
  simpa only [zero_add] using harmonic_height_estimate_approx D hm hc hd hk hRic hR hL
    hp hq hsmall hU hsub hcont hsm hhar (τ := 0) (by
      intro y hy
      simp only [hbd y hy, sub_self, abs_zero, le_refl]) hx

end CheegerColding
