import CheegerColding.DistanceSupport
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition

/-!
# A lower support for the distance cutoff in the gradient estimate

The cutoff equals a constant on the central ball and vanishes at the
outer sphere. At the join radius a quadratic smooth support is enough.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X]
  {g : RiemannianMetric (m + 1) X}

/-- The radial function prior to squaring in the maximum principle. -/
def cutoff (o : X) (R : ℝ) (x : X) : ℝ :=
  R ^ 2 - (max (2 * R) (dist o x) - 2 * R) ^ 2

private theorem truncated_radius (D : LeviCivitaData g) [ConnectedSpace X]
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {o : X} {R : ℝ} (hR : 0 < R) {x : X} (hx : x ∈ ball o (3 * R)) :
    ∃ F : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F x = max (2 * R) (dist o x) ∧ (∀ᶠ y in 𝓝 x, dist o y ≤ F y) ∧
      g.inner x (D.gradient F x) (D.gradient F x) ≤ 1 ∧
      (F x - 2 * R) * D.laplacian F x ≤ m + m * k * R + 1 := by
  rcases lt_or_ge (dist o x) (2 * R) with hr | hr
  · refine ⟨fun _ => 2 * R, contMDiff_const, (max_eq_left hr.le).symm, ?_, ?_, ?_⟩
    · exact ((continuous_const.dist continuous_id).continuousAt.eventually
        (gt_mem_nhds hr)).mono (fun _ h => le_of_lt h)
    · simp [LeviCivitaData.gradient, mvfderiv_const]
    · simp only [sub_self, zero_mul]
      positivity
  have hd0 : 0 < dist o x := by linarith
  obtain ⟨F, hF, hf, he, hu, hl⟩ := distance_support D hm hc hd hk hRic o x
    (dist_pos.mp hd0) (by positivity : 0 < 1 / R)
  refine ⟨F, hF, hf.trans (max_eq_right hr).symm, he, hu.le, ?_⟩
  rw [hf]
  have ht : dist o x < 3 * R := by rwa [dist_comm, ← mem_ball]
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg m) hR
    (show R ≤ dist o x by linarith)
  calc
    _ ≤ (dist o x - 2 * R) * (m / R + m * k + 1 / R) :=
      mul_le_mul_of_nonneg_left (hl.trans (by linarith)) (by linarith)
    _ ≤ R * (m / R + m * k + 1 / R) := by gcongr; linarith
    _ = _ := by field_simp

/-- At every interior point the radial function admits a smooth lower
support with uniform gradient and Laplacian bounds. -/
theorem cutoff_support (D : LeviCivitaData g) [ConnectedSpace X]
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ y v, -(m : ℝ) * k ^ 2 * g.inner y v v ≤ D.ricci y v v)
    {o : X} {R : ℝ} (hR : 0 < R) {x : X} (hx : x ∈ ball o (3 * R)) :
    ∃ φ : X → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ ∧
      φ x = cutoff o R x ∧ 0 < φ x ∧ φ x ≤ R ^ 2 ∧
      (∀ᶠ y in 𝓝 x, φ y ^ 2 ≤ cutoff o R y ^ 2) ∧
      g.inner x (D.gradient φ x) (D.gradient φ x) ≤ 4 * R ^ 2 ∧
      -(2 * m + 4 + 2 * m * k * R) ≤ D.laplacian φ x := by
  obtain ⟨F, hF, hf, he, hu, hl⟩ := truncated_radius D hm hc hd hk hRic hR hx
  let f := fun t : ℝ => R ^ 2 - (t - 2 * R) ^ 2
  have hs : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have h₁ : deriv f = fun t => -2 * (t - 2 * R) := by
    ext t
    have hh := (((hasDerivAt_id' t).sub_const (2 * R)).pow 2).const_sub (R ^ 2)
    simpa only [f, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, neg_mul] using hh.deriv
  have h₂ : deriv (deriv f) (F x) = -2 := by
    rw [h₁]
    simp
  have hφ : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ (f ∘ F) := hs.contMDiff.comp hF
  have h₀ : 0 ≤ F x - 2 * R := sub_nonneg.mpr (hf.symm ▸ le_max_left _ _)
  have hr : F x - 2 * R < R := by
    have ht : dist o x < 3 * R := by rwa [dist_comm, ← mem_ball]
    rw [hf]
    linarith [max_lt (show 2 * R < 3 * R by linarith) ht]
  have hsq : (F x - 2 * R) ^ 2 < R ^ 2 := by gcongr
  have hp : 0 < (f ∘ F) x := sub_pos.mpr hsq
  refine ⟨f ∘ F, hφ, by simp [f, hf, cutoff], hp,
    sub_le_self _ (sq_nonneg _), ?_, ?_, ?_⟩
  · filter_upwards [he, hφ.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    have hy₁ : f (F y) ≤ cutoff o R y := by
      apply sub_le_sub_left
      rcases le_total (dist o y) (2 * R) with H | H
      · rw [max_eq_left H, sub_self]
        simpa using sq_nonneg (F y - 2 * R)
      · rw [max_eq_right H]
        exact pow_le_pow_left₀ (sub_nonneg.mpr H) (sub_le_sub_right hy _) _
    exact pow_le_pow_left₀ (le_of_lt hy') hy₁ _
  · rw [D.gradient_comp ((hF x).mdifferentiableAt (by simp))
      (hs.differentiable (by simp) _), h₁]
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hu (sq_nonneg (F x - 2 * R))]
  · rw [D.laplacian_comp hF hs, h₂, h₁]
    linarith only [hl, hu]

end CheegerColding.GradientEstimate
