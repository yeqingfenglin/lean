import KahlerRigidity.CheegerColding.WeakVolume

/-!
# Geodesic contractions in a Euclidean blow-down

The Euclidean identity for the square of the distance to a barycenter
controls every choice of the intermediate point of a minimizing segment.
A contraction toward a distant sampled point then approximates translation
on a fixed ball. The order of the two limits allows the comparison radius
to depend on the contraction parameter.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding.BlowDown

open Filter Metric
open scoped Topology

variable {k : ℕ}

/-- The variance identity for two points in the Euclidean model. -/
private theorem interpolation_identity (u z x : EuclideanSpace ℝ (Fin k)) {s : ℝ} (hs : 0 ≤ s) :
    dist z ((1-s) • u + s • x)^2 =
      (1-s) * dist u z^2 + s * dist z x^2 - s*(1-s) * dist u x^2 := by
  have ha : z - ((1-s) • u + s • x) = (z-u) - s • (x-u) := by
    rw [sub_smul,one_smul,smul_sub]
    abel
  have hb : z - x = (z-u) - (x-u) := by abel
  rw [dist_comm u z,dist_comm u x]
  simp only [dist_eq_norm]
  rw [ha,hb,norm_sub_sq_real (z-u) (s • (x-u)),norm_sub_sq_real (z-u) (x-u),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  ring

private theorem squared_error {d v B η : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hb : d ≤ B) (hη : η ≤ 1) (he : |d-v| ≤ η) :
    |d^2 - v^2| ≤ η * (2*B+1) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hd hv),mul_comm (d+v)]
  exact mul_le_mul he (by linarith only [hb,hη,(abs_le.mp he).1]) (by positivity)
    ((abs_nonneg _).trans he)

/-- Stability of the interpolation identity under perturbation of the
three side lengths of a degenerate triangle. -/
private theorem interpolation_estimate (u z x : EuclideanSpace ℝ (Fin k)) {s d B η ε : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 1) (hd : 0 ≤ d) (hb : d ≤ B) (hη : η ≤ 1) (hε : 0 < ε)
    (hsmall : η * (2*B+1) ≤ ε^2/4)
    (h₁ : |s*d - dist u z| ≤ η) (h₂ : |(1-s)*d - dist z x| ≤ η)
    (h₃ : |d - dist u x| ≤ η) :
    dist z ((1-s) • u + s • x) < ε := by
  have hq : 0 ≤ 1-s := sub_nonneg.mpr hs'
  have hA := (abs_le.mp ((squared_error (mul_nonneg hs hd) dist_nonneg
    ((mul_le_of_le_one_left hd hs').trans hb) hη h₁).trans hsmall)).1
  have hB := (abs_le.mp ((squared_error (mul_nonneg hq hd) dist_nonneg
    ((mul_le_of_le_one_left hd (by linarith)).trans hb) hη h₂).trans hsmall)).1
  have hC := (abs_le.mp ((squared_error hd dist_nonneg hb hη h₃).trans hsmall)).2
  have hprod := mul_nonneg hs hq
  have hle : s*(1-s) ≤ 1 := (mul_le_of_le_one_right hs (by linarith)).trans hs'
  rw [← sq_lt_sq₀ dist_nonneg hε.le,interpolation_identity u z x hs]
  linarith only [mul_le_mul_of_nonneg_left hA hq,mul_le_mul_of_nonneg_left hB hs,
    mul_le_mul_of_nonneg_left hC hprod,mul_le_mul_of_nonneg_right hle (sq_nonneg ε),
    sq_pos_of_pos hε]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k)))

/-- Uniform distance distortion for two variable source points. -/
theorem coordinates_pair_dist (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ y ∈ D.sourceBall i 0 R, ∀ w ∈ D.sourceBall i 0 R,
      |dist y w / D.scale i - dist (D.coordinates i y) (D.coordinates i w)| ≤ δ := by
  filter_upwards [D.coordinates_close R hR (δ/3) (by positivity),
    D.approx (R+1) (by positivity) (δ/3) (by positivity)] with i hc ha
  intro y hy w hw
  have hr := D.pos i
  obtain ⟨hy',he⟩ := hc y ((dist_comm _ _).trans_le (mem_ball.mp hy).le)
  obtain ⟨hw',he'⟩ := hc w ((dist_comm _ _).trans_le (mem_ball.mp hw).le)
  have heu := (div_lt_iff₀ hr).mpr (he.trans_eq (mul_comm ..))
  have hev := (div_lt_iff₀ hr).mpr (he'.trans_eq (mul_comm ..))
  have hm := abs_le.mp (ha.distortion (D.coordinates i y) (D.coordinates i w)
    (by simpa using hy') (by simpa using hw'))
  have hl := div_le_div_of_nonneg_right
    (dist_triangle4_left y w (D.sample i (D.coordinates i y)) (D.sample i (D.coordinates i w))) hr.le
  have hu := div_le_div_of_nonneg_right
    (dist_triangle4_right y w (D.sample i (D.coordinates i y)) (D.sample i (D.coordinates i w))) hr.le
  rw [add_div,add_div] at hl hu
  rw [abs_le]
  constructor <;> linarith only [heu,hev,hm,hl,hu]

/-- At a fixed contraction parameter, every minimizing segment maps close
to Euclidean affine interpolation, uniformly in the starting point. -/
theorem geodesic_interpolation_close (L : ℝ) (hL : 0 < L) (x : EuclideanSpace ℝ (Fin k))
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ D.sourceBall i 0 L, ∀ w : X,
      dist y w = s * dist y (D.sample i x) →
      dist w (D.sample i x) = (1-s) * dist y (D.sample i x) →
      dist (D.coordinates i w) ((1-s) • D.coordinates i y + s • x) < ε := by
  let B := L + (2 + ‖x‖)
  let R := L + B
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  have hx : ‖x‖ ≤ R := by unfold R B; linarith
  let η := min 1 (ε^2/4 / (2*B+1))
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η * (2*B+1) ≤ ε^2/4 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  filter_upwards [D.bounds x,D.coordinates_pair_dist R hR η hη,
    D.coordinate_dist x hR hx hη] with i hi hpair hcoord
  intro y hy w hw hw'
  have hr := D.pos i
  have hy' : dist y (D.center i) < D.scale i * L := mem_ball.mp hy
  have hb : dist y (D.sample i x) < D.scale i * B := by
    unfold B
    rw [mul_add]
    exact (dist_triangle _ (D.center i) _).trans_lt (add_lt_add_of_lt_of_le hy' hi)
  have hyR : y ∈ D.sourceBall i 0 R :=
    mem_ball.mpr (hy'.trans_le (mul_le_mul_of_nonneg_left (by unfold R; linarith) hr.le))
  have hwR : w ∈ D.sourceBall i 0 R := by
    change dist w (D.center i) < D.scale i * (L+B)
    rw [mul_add]
    have hu := (mul_le_of_le_one_left (dist_nonneg (x := y) (y := D.sample i x)) hs').trans hb.le
    have ht := dist_triangle w y (D.center i)
    rw [dist_comm w y,hw] at ht
    linarith only [ht,hu,hy']
  have hb' : dist y (D.sample i x) / D.scale i ≤ B :=
    (div_le_iff₀ hr).mpr (by rw [mul_comm]; exact hb.le)
  refine interpolation_estimate (D.coordinates i y) (D.coordinates i w) x hs hs'
    (div_nonneg dist_nonneg hr.le) hb' (show η ≤ 1 from min_le_left ..) hε hsmall ?_ ?_ ?_
  · simpa only [hw,mul_div_assoc] using hpair y hyR w hwR
  · simpa only [hw',mul_div_assoc] using hcoord w hwR
  · exact hcoord y hyR

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The intermediate point remains in a common bounded source ball, even
though the destination diverges as the contraction parameter vanishes. -/
theorem contraction_bounded (L : ℝ) (hL : 0 < L) (t : EuclideanSpace ℝ (Fin k)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ y ∈ D.sourceBall i 0 L, ∀ w : X,
      dist y w = s * dist y (D.sample i (s⁻¹ • t)) →
      w ∈ D.sourceBall i 0 (2*L + ‖t‖ + 2) := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with s hs hs'
  change 0 < s at hs
  filter_upwards [D.bounds (s⁻¹ • t)] with i hi
  intro y hy w hw
  have hr := D.pos i
  have hy' : dist y (D.center i) < D.scale i * L := mem_ball.mp hy
  have hb : dist y (D.sample i (s⁻¹ • t)) ≤ D.scale i * (L + (2 + ‖s⁻¹ • t‖)) := by
    rw [mul_add]
    exact (dist_triangle _ (D.center i) _).trans (add_le_add hy'.le hi)
  have hnorm : s * ‖s⁻¹ • t‖ = ‖t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),mul_inv_cancel_left₀ hs.ne']
  have hu : dist y w ≤ D.scale i * (L + 2 + ‖t‖) := by
    rw [hw]
    refine (mul_le_mul_of_nonneg_left hb hs.le).trans ?_
    rw [mul_left_comm s]
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [hnorm,mul_le_of_le_one_left hL.le hs'.le,hs']
  change dist w (D.center i) < D.scale i * (2*L + ‖t‖ + 2)
  rw [dist_comm] at hu
  linarith only [dist_triangle w y (D.center i),hu,hy']

/-- A contraction toward a far sampled point approaches translation as
the contraction parameter tends to zero after the blow-down limit. -/
theorem contraction_close (L : ℝ) (hL : 0 < L) (t : EuclideanSpace ℝ (Fin k)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ i in atTop, ∀ y ∈ D.sourceBall i 0 L, ∀ w : X,
      dist y w = s * dist y (D.sample i (s⁻¹ • t)) →
      dist w (D.sample i (s⁻¹ • t)) = (1-s) * dist y (D.sample i (s⁻¹ • t)) →
      dist (D.coordinates i w) (D.coordinates i y + t) < δ := by
  have hbound : 0 < δ/2 / (L+1) := by positivity
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hbound)] with s hs hs' he
  change 0 < s at hs
  filter_upwards [D.geodesic_interpolation_close L hL (s⁻¹ • t) hs.le hs'.le (δ/2) (half_pos hδ),
    D.coordinates_close L hL 1 zero_lt_one] with i hi hc
  intro y hy w hw hw'
  have hu := hi y hy w hw hw'
  rw [smul_inv_smul₀ hs.ne' t] at hu
  have hn := (hc y ((dist_comm _ _).trans_le (mem_ball.mp hy).le)).1
  have hd : dist ((1-s) • D.coordinates i y + t) (D.coordinates i y + t) < δ/2 := by
    rw [dist_add_right,sub_smul,one_smul,dist_eq_norm,sub_right_comm,sub_self,
      zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hn hs.le).trans_lt ((lt_div_iff₀ (by positivity)).mp he)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu hd).trans_eq (add_halves _))

end KahlerRigidity.CheegerColding.BlowDown
