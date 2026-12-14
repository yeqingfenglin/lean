import CheegerColding.AnnularComparison

/-!
# Uniform small excess for a nearly nonnegative Ricci lower bound

Constants are chosen before the manifold, so the conclusion applies
to sequences with changing topology and collapsing ball volumes.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Metric Set
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

private theorem profile_gap (hm : 0 < m) {R B : ℝ} (hR : 0 < R) (hb : 0 < B) :
    radialProfile m (2*R) B (2*R) + B*R^2 < radialProfile m (2*R) B R := by
  have h₁ : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm
  unfold radialProfile
  rw [pow_add,mul_pow (2:ℝ) R m]
  field_simp
  nlinarith only [h₁]

/-- Numeric parameters for a prescribed observation radius and tolerance. -/
theorem excess_parameters (m : ℕ) (hm : 0 < m) (R ε : ℝ) (hR : 0 < R) (he : 0 < ε) :
    ∃ B δ L : ℝ, 0 < B ∧ 0 < δ ∧ 0 < L ∧
      (m:ℝ)*δ*(2*R) ≤ 1 ∧ 1/L + δ ≤ B ∧ δ ≤ B*R^2 ∧
      δ + 2*(ε/8) + 2*B*(2*R)^(m+2)/(ε/8)^m < ε := by
  let B := (ε/8) * (ε/8)^m / (2*R)^(m+2)
  have hb : 0 < B := by unfold B; positivity
  let δ := min (min (B/2) (B*R^2)) (min (ε/4) (1 / (m*(2*R))))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ B/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hd' : δ ≤ ε/4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₀ : δ ≤ 1 / (m*(2*R)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨B,δ,2/B,hb,hδ,by positivity,?_,?_,(min_le_left _ _).trans (min_le_right _ _),?_⟩
  · rw [le_div_iff₀ (by positivity)] at h₀
    linarith
  · rw [show 1 / (2/B) = B/2 by field_simp]; linarith
  · rw [show 2*B*(2*R)^(m+2)/(ε/8)^m = 2*(ε/8) by unfold B; field_simp]
    linarith

variable {k R ε : ℝ}

/-- Comparison at a point within R of a point o of small excess. -/
theorem small_excess_aux
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hR : 0 < R) (he : 0 < ε) {B δ L : ℝ}
    (hb : 0 < B) (hL : 0 < L) (h₁ : (m:ℝ)*δ*(2*R) ≤ 1)
    (h₂ : 1/L + δ ≤ B) (h₃ : δ ≤ B*R^2)
    (h₄ : δ + 2*(ε/8) + 2*B*(2*R)^(m+2)/(ε/8)^m < ε)
    (hkδ : k ≤ δ) {p q o x : X} (hp : L + 3*R ≤ dist p o)
    (hq : L + 3*R ≤ dist q o) (ho : excess p q o < δ) (hx : dist x o ≤ R) :
    excess p q x < ε := by
  have hd' : (m:ℝ) + m*k*(2*R) ≤ (m:ℝ)+1 := by
    have h : (m:ℝ)*k*(2*R) ≤ m*δ*(2*R) := by gcongr
    linarith
  have hp' : 2*R+L ≤ dist p x := by linarith [dist_triangle p x o]
  have hq' : 2*R+L ≤ dist q x := by linarith [dist_triangle q x o]
  have h := annular_comparison D hm hc hd hk hRic hm hb hd' hL hp' hq'
    (by linarith) (show 0 < ε/8 by positivity) (by linarith : dist x o < 2*R)
  have hw : ε/8 < dist x o → radialProfile m (2*R) B (2*R) <
      radialProfile m (2*R) B (dist x o) - excess p q o := by
    intro hxo
    have hle := (radialProfile.strictAnti (R := 2*R) hm hb).antitoneOn
      (show dist x o ∈ Ioc 0 (2*R) from ⟨by linarith,by linarith⟩)
      (show R ∈ Ioc 0 (2*R) from ⟨hR,by linarith⟩) hx
    linarith only [hle,profile_gap hm hR hb,h₃,ho]
  linarith only [h hw,ho,h₄]

/-- Cheeger–Colding small-excess estimate. The numbers δ and L depend
only on the real dimension m+1, the radius R and the tolerance ε. -/
theorem small_excess (m : ℕ) (hm : 0 < m) (R ε : ℝ) (hR : 0 < R) (he : 0 < ε) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
    ∀ {M : Type*} [MetricSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M] [IsManifold (𝓡 (m+1)) ∞ M]
      {g : RiemannianMetric (m+1) M} (D : LeviCivitaData g),
    MetricComplete g → (∀ x y, dist x y = (g.edist x y).toReal) →
    ∀ {k : ℝ}, 0 ≤ k → k ≤ δ →
    (∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v) →
    ∀ {p q o : M}, L ≤ dist p o → L ≤ dist q o → excess p q o < δ →
    ∀ x ∈ closedBall o R, excess p q x < ε := by
  obtain ⟨B,δ,L,hb,hδ,hL,h₁,h₂,h₃,h₄⟩ := excess_parameters m hm R ε hR he
  refine ⟨δ,L+3*R,hδ,by positivity,?_⟩
  intro M _ _ _ _ g D hc hd k hk hkd hRic p q o hp hq ho x hx
  exact small_excess_aux D hm hc hd hk hRic hR he hb hL h₁ h₂ h₃ h₄ hkd hp hq ho
    (mem_closedBall.mp hx)

end CheegerColding
