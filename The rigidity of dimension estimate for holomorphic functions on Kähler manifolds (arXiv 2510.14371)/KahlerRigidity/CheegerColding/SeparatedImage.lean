import KahlerRigidity.CheegerColding.WeakVolume

/-!
# Boundary separation in a blow-down chart

A compact annulus in the limit maps a positive distance away from the image
of the center. Distance distortion puts the coordinates of a corresponding
source sphere inside this annulus, even for discontinuous coordinate maps.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding.BlowDown

open Filter Metric Set

variable {k n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => Fin n → ℂ

/-- A uniform positive separation between the image of a moving boundary
sphere and the image of its limiting center. -/
theorem image_separation (B : BlowDown X (0 : E)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {F : E → H} (hF : Continuous F) {x : E} {R : ℝ} (hR : 0 < R)
    (hinj : Set.InjOn F (closedBall x R)) {f : ℕ → X → H}
    (hu : ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ y ∈ B.sourceBall (φ i) 0 L, dist (f i y) (F (B.coordinates (φ i) y)) < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ y ∈ sphere (B.sample (φ i) x)
      (B.scale (φ i) * (R/2)), 3*δ ≤ dist (f i y) (F x) := by
  let K := closedBall x R \ ball x (R/4)
  have hK : IsCompact K := (isCompact_closedBall x R).diff isOpen_ball
  have hsep : F x ∈ (F '' K)ᶜ := by
    rintro ⟨z, hz, he⟩
    exact hz.2 ((hinj hz.1 (mem_closedBall_self hR.le) he).symm ▸
      (mem_ball_self (x := x) (by positivity : 0 < R/4)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (hK.image hF).isClosed.isOpen_compl _ hsep
  let L := 2 + ‖x‖ + R + 1
  have hL : 0 < L := by unfold L; positivity
  have hx : ‖x‖ ≤ L := by unfold L; linarith
  refine ⟨ε/4, by positivity, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (B.bounds x),
    hφ.tendsto_atTop.eventually (B.coordinate_dist x hL hx (by positivity : 0 < R/4)),
    hu L hL (ε/4) (by positivity)] with i hi hd he
  intro y hy
  have hs := B.pos (φ i)
  rw [mem_sphere] at hy
  have hy' : y ∈ B.sourceBall (φ i) 0 L := by
    apply mem_ball.mpr
    change dist y (B.center (φ i)) < B.scale (φ i) * L
    refine (dist_triangle y (B.sample (φ i) x) (B.center (φ i))).trans_lt ?_
    rw [hy, dist_comm _ (B.center _)]
    refine (add_le_add le_rfl hi).trans_lt ?_
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left (by unfold L; linarith) hs
  have hz := hd y hy'
  rw [hy, mul_div_cancel_left₀ _ hs.ne'] at hz
  obtain ⟨hl, hu'⟩ := abs_le.mp hz
  have hmem : B.coordinates (φ i) y ∈ K := by
    refine ⟨mem_closedBall.mpr (by linarith), ?_⟩
    rw [mem_ball]
    linarith
  have hg : ε ≤ dist (F (B.coordinates (φ i) y)) (F x) := by
    exact le_of_not_gt fun hlt => hball (mem_ball.mpr hlt) ⟨_, hmem, rfl⟩
  have ht := dist_triangle (F (B.coordinates (φ i) y)) (f i y) (F x)
  rw [dist_comm _ (f i y)] at ht
  linarith only [hg, ht, he y hy']

end KahlerRigidity.CheegerColding.BlowDown
