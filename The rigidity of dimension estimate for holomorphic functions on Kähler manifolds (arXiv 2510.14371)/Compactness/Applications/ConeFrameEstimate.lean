import Applications.ConeFrameGradient
import Applications.ConeFrameAppend

/-!
# Bounds on the new radial coordinate

Subtracting the identity from the radial Hessian allows its squared
norm to be bounded by the mean defect and the dimension.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



open GradientEstimate

private theorem smul_small {d P M : ℝ} (hR : 0 < R)
    (hd : R/10 ≤ d) (hT : P ≤ a * R^2) (ha : 0 ≤ a) (hM : 100*a ≤ M) :
    d⁻¹^2 * P ≤ M := by
  have hd' : 0 < d := by linarith
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine hT.trans ?_
  calc
    _ ≤ d^2 * (100*a) := by
      have hn := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) ha
      linarith only [hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (sq_nonneg d)

private theorem scaled_hessian_bound {d L : ℝ} (hR : 0 < R)
    (hd : R/10 ≤ d) (hs : 0 < s) (hs' : s ≤ a*R)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : L ≤ a)
    (hε : 400*((m:ℝ)+2)*a ≤ ε) :
    d⁻¹^2 * (2*L + 2*((m:ℝ)+1)) ≤ ε / s^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hs),mul_assoc]
  apply smul_small hR hd (a := (2*((m:ℝ)+2))*a) _ (by positivity) (by nlinarith)
  calc
    _ ≤ 2*((m:ℝ)+2) * (a*R)^2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ hs.le hs' 2) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith : a^2 ≤ a) (by positivity)) (sq_nonneg _)

omit [MeasurableSpace X] [BorelSpace X] in
theorem radial_gram_bound (D : LeviCivitaData g) (u : X → ℝ) (hR : 0 < R)
    (hd : R/10 ≤ dist q x) (hx : dist q x ≤ R/4)
    (ha : a ≤ 1/12) (hs : s ≤ a*R) {y : X} (hy : y ∈ ball x s) :
    let f := fun z => (dist q x)⁻¹ * u z
    |g.inner y (D.gradient f y) (D.gradient f y) - 1| ≤
      (dist q x)⁻¹^2 * (|energy D u y - dist q y^2| + a*R^2) := by
  intro f
  have hp : 0 < dist q x := by linarith
  have h₁ : |dist q y - dist q x| ≤ a*R := by
    rw [dist_comm q y,dist_comm q x]
    exact (abs_dist_sub_le _ _ _).trans ((mem_ball.mp hy).le.trans hs)
  have h₂ : dist q y + dist q x ≤ R := by
    nlinarith [(abs_le.mp h₁).2]
  have h₃ : |dist q y^2 - dist q x^2| ≤ a*R^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have h := (abs_nonneg _).trans h₁
    rw [mul_comm]
    refine (mul_le_mul h₁ h₂ (add_nonneg dist_nonneg dist_nonneg) h).trans_eq ?_
    ring
  have he : g.inner y (D.gradient f y) (D.gradient f y) - 1 =
      (dist q x)⁻¹^2 * (energy D u y - dist q x^2) := by
    unfold f energy
    simp only [gradient_scalar_mul,map_smul,smul_apply,smul_eq_mul]
    field_simp
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ (dist q y^2) _).trans
    (add_le_add_right h₃ _)) (sq_nonneg _)

variable [ConnectedSpace X]

theorem radial_hessian_mean (hu : Sharp K q R δ u) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hR : 0 < R) (hdx : R/10 ≤ dist q x) (hs : 0 < s) (hs' : s ≤ a*R)
    (ha : 0 < a) (ha' : a ≤ 1/12) (hδ : 0 ≤ δ) (hε : 400*((m:ℝ)+2)*a ≤ ε)
    {L : ℝ} (hv : g.volumeMeasure.real (ball q R) ≤ L * g.volumeMeasure.real (ball x s))
    (hL : δ*L ≤ a) (hsub : ball x s ⊆ ball q R) :
    MeanBound g.volumeMeasure (ball x s)
      (hessianSq D (fun y => (dist q x)⁻¹ * u y)) (ε / s^2) := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  have hf := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd x s hs
  have hh := frame_restrict hu.hessianMean (hessianError_nonneg _ _) hδ hsub hv
  have h := ((hh.mul (show (0:ℝ) ≤ 2 by norm_num)).add
    (MeanBound.const hf (2*((m:ℝ)+1)))).mul (sq_nonneg (dist q x)⁻¹)
  have hsm : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => (dist q x)⁻¹ * u y) := contMDiff_const.mul hu.smooth
  have hi : IntegrableOn (hessianSq D (fun y => (dist q x)⁻¹ * u y)) (ball x s) g.volumeMeasure :=
    integrable_ball_of_continuous (D.contMDiff_hessian_normSq hsm).continuous _ _
  apply (h.mono measurableSet_ball hi _).weaken
  · exact scaled_hessian_bound hR hdx hs hs' ha (by linarith) hL hε
  intro y _
  rw [hessianSq_scalar]
  exact mul_le_mul_of_nonneg_left (hessianSq_defect D hu.smooth y) (sq_nonneg _)

theorem radial_square_mean (hu : Sharp K q R δ u) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hR : 0 < R) (hdx : R/10 ≤ dist q x) (hx : dist q x ≤ R/4)
    (hs : 0 < s) (hs' : s ≤ a*R)
    (ha : 0 < a) (ha' : a ≤ 1/12) (hδ : 0 ≤ δ) (hε : 200*a ≤ ε)
    {L : ℝ} (hv : g.volumeMeasure.real (ball q R) ≤ L * g.volumeMeasure.real (ball x s))
    (hL : δ*L ≤ a) (hsub : ball x s ⊆ ball q R) :
    let f := fun y => (dist q x)⁻¹ * u y
    MeanBound g.volumeMeasure (ball x s)
      (fun y => |g.inner y (D.gradient f y) (D.gradient f y) - 1|) ε := by
  intro f
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  have hf := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd x s hs
  have hh := frame_restrict hu.gradientMean (fun _ => abs_nonneg _) (by positivity) hsub hv
  have h := (hh.add (MeanBound.const hf (a*R^2))).mul (sq_nonneg (dist q x)⁻¹)
  have hsm : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f := contMDiff_const.mul hu.smooth
  have hi : IntegrableOn (fun y => |g.inner y (D.gradient f y) (D.gradient f y) - 1|)
      (ball x s) g.volumeMeasure :=
    integrable_ball_of_continuous
      (((D.contMDiff_inner_gradient hsm hsm).continuous.sub continuous_const).abs) _ _
  apply (h.mono measurableSet_ball hi _).weaken
  · apply smul_small hR hdx (a := 2*a) _ (by positivity) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg R)]
  exact fun _ hy => radial_gram_bound D u hR hdx hx ha' hs' hy

end CheegerColding.ConePotential
