import CheegerColding.RicciTransport
import CheegerColding.SegmentMinimum
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# A uniform bound for the far half of a segment

For endpoints in a common ball use polar coordinates of radius twice
that radius, with the first endpoint as pole. A one-time transport plan
suffices. No measurable dependence on the time or pole is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Set PoincareMT
open scoped Manifold ContDiff Bundle ENNReal

namespace CheegerColding

/-- Uniform upper bound for the radial transport density, t ≥ 1/2. -/
def segmentConstant (n : ℕ) (k R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (k*(2*R))^(n-1)) * ENNReal.ofReal ((1/2:ℝ)^n)⁻¹

theorem segmentConstant_ne_top (n : ℕ) (k R : ℝ) : segmentConstant n k R ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

@[simp] theorem segmentConstant_zero (n : ℕ) (R : ℝ) :
    segmentConstant n 0 R = 2^n := by
  simp [segmentConstant, ← inv_pow, ENNReal.ofReal_pow]

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

theorem segment_half_lsc (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    {o : X} {R : ℝ} (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {B : Set X} (hB : MeasurableSet B) (hsub : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) {x : X} (hx : x ∈ ball o R)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    (∫⁻ y in B, segmentMinimum f x y t ∂g.volumeMeasure) ≤
      segmentConstant n k R * ∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have h₁ : B ⊆ ball x (2*R) := hsub.trans (ball_subset_ball' (by
    linarith [mem_ball.mp hx,dist_comm o x]))
  have h₂ : ball x (2*R) ⊆ ball o (3*R) := ball_subset_ball' (by linarith [mem_ball.mp hx])
  obtain ⟨plan,hplan₁,hplan₂,hgeo⟩ := measureContraction_of_ricci D hn hc hd hk
    (by positivity : 0 < 2*R) (fun z hz => hric z (h₂ hz)) hB h₁
    (by linarith [ht.1] : 0 < t) ht.2
  have hm : Measurable (fun y => segmentMinimum f x y t) :=
    (measurable_segmentMinimum_of_lowerSemicontinuous hf).comp ((measurable_const.prodMk measurable_id).prodMk
      measurable_const)
  let K := ENNReal.ofReal (Real.exp (k*(2*R))^(n-1)) * ENNReal.ofReal (t^n)⁻¹
  have hK : K ≤ segmentConstant n k R := by
    unfold K segmentConstant
    have : 0 < t := by linarith [ht.1]
    have := ht.1
    gcongr
  rw [← hplan₁,lintegral_map hm measurable_fst]
  calc
    _ ≤ ∫⁻ u, f u.2 ∂plan := by
      refine lintegral_mono_ae ?_
      filter_upwards [hgeo] with u hu
      apply segmentMinimum_le f (z := u.2)
      · rw [dist_comm x u.2, hu.2,dist_comm]
      · rw [dist_comm u.2 u.1, hu.1,dist_comm]
    _ = ∫⁻ z, f z ∂(plan.map Prod.snd) := (lintegral_map hf.measurable measurable_snd).symm
    _ ≤ ∫⁻ z, f z ∂(K • g.volumeMeasure.restrict (ball x (2*R))) :=
      lintegral_mono' hplan₂ le_rfl
    _ ≤ _ := by
      rw [lintegral_smul_measure,smul_eq_mul]
      exact (mul_le_mul_left hK _).trans (mul_le_mul_right (lintegral_mono_set h₂) _)

theorem segment_half (D : LeviCivitaData g)
    (hn : 1 ≤ n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    {o : X} {R : ℝ} (hR : 0 < R)
    (hric : ∀ x ∈ ball o (3*R), ∀ v : TangentSpace (𝓡 n) x,
      -(((n:ℝ)-1) * k^2) * g.inner x v v ≤ D.ricci x v v)
    {B : Set X} (hB : MeasurableSet B) (hsub : B ⊆ ball o R)
    {f : X → ℝ≥0∞} (hf : Continuous f) {x : X} (hx : x ∈ ball o R)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    (∫⁻ y in B, segmentMinimum f x y t ∂g.volumeMeasure) ≤
      segmentConstant n k R * ∫⁻ z in ball o (3*R), f z ∂g.volumeMeasure :=
  segment_half_lsc D hn hc hd hk hR hric hB hsub hf.lowerSemicontinuous hx ht

end CheegerColding
