import KahlerRigidity.CheegerColding.WeakVolume

/-!
# Contact points for distance barriers on varying spaces

An upper test on the Euclidean model is lifted by using distances to
fixed sample points. A maximizer on a compact source ball supplies a
nearby model point. Strict contact will force the maximizing points
into the interior as the poles recede.
-/

noncomputable section
set_option autoImplicit false
namespace KahlerRigidity.CheegerColding
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace

variable {X : Type*} [MetricSpace X] {m k : ℕ}

/-- The consequence of Laplacian comparison at an upper contact point.
The additive distance offset and the lower bound use the same scale. -/
def DistanceComparison (m : ℕ) (u : X → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → X) (c b : ι → ℝ) (A r : ℝ) (x : X),
    0 < A → 0 < r → (∀ j, A/2 ≤ dist (p j) x / r) →
    (∀ j, 0 < 2*c j*(dist (p j) x/r - A) + b j) →
    IsLocalMax (fun y => u y - ∑ j, (c j * (dist (p j) y/r - A)^2 +
      b j * (dist (p j) y/r - A))) x →
    0 ≤ ∑ j, (2*c j + (2*c j*(dist (p j) x/r - A) + b j) * (4*(m:ℝ)/A))

namespace BlowDown

variable [MeasurableSpace X] [OpensMeasurableSpace X] [ProperSpace X]
  {B : BlowDown X (0 : EuclideanSpace ℝ (Fin k))} {φ : ℕ → ℕ}
  {u : ℕ → X → ℝ} {F : EuclideanSpace ℝ (Fin k) → ℝ}

/-- Local convergence read back through the common measurable projections. -/
def Projected (B : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) (φ : ℕ → ℕ)
    (u : ℕ → X → ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ y ∈ B.sourceBall (φ i) 0 L, dist (u i y) (F (B.coordinates (φ i) y)) < ε

theorem contact {ι : Type} [Fintype ι] (hφ : StrictMono φ)
    (hu : ∀ i, Continuous (u i)) (hc : ∀ i, DistanceComparison m (u i))
    (hp : B.Projected φ u F) (x : EuclideanSpace ℝ (Fin k)) (hx :
      Tendsto (fun i => u i (B.sample (φ i) x)) atTop (𝓝 (F x)))
    {R A ε : ℝ} (hR : 0 < R) (hA : 0 < A) (hε : 0 < ε)
    (v : ι → EuclideanSpace ℝ (Fin k)) (hv : ∀ j, ‖v j‖ = 1) (c b : ι → ℝ) :
    ∃ (z : EuclideanSpace ℝ (Fin k)) (q w : ι → ℝ),
      dist z x ≤ R + ε ∧
      (∀ j, |q j - (dist z (x - A • v j) - A)| ≤ ε) ∧
      (∀ j, |w j| ≤ ε) ∧
      F x - (∑ j, (c j * (w j)^2 + b j * w j)) ≤
        F z - (∑ j, (c j * (q j)^2 + b j * q j)) + 2*ε ∧
      (dist z x + ε < R → (∀ j, A/2 ≤ q j + A) → (∀ j, 0 < 2*c j*q j + b j) →
        0 ≤ ∑ j, (2*c j + (2*c j*q j + b j) * (4*(m:ℝ)/A))) := by
  let a := fun j => x - A • v j
  let L := 2 + ‖x‖ + R + 1
  let T := L + A
  have hL : 0 < L := by unfold L; positivity
  have hT : 0 < T := by unfold T; positivity
  have hxt : ‖x‖ ≤ T := by unfold T L; linarith
  have ha (j : ι) : ‖a j‖ ≤ T := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hA,hv,mul_one]
    unfold T L
    linarith
  have hδ (j : ι) := hφ.tendsto_atTop.eventually (B.coordinate_dist (a j) hT (ha j) hε)
  obtain ⟨i,hi,hb,he,hx',hx'',hj⟩ := ((hp L hL ε hε).and
    ((hφ.tendsto_atTop.eventually (B.bounds x)).and
    ((hφ.tendsto_atTop.eventually (B.approx T hT ε hε)).and
    ((hx.eventually (ball_mem_nhds _ hε)).and
    ((hφ.tendsto_atTop.eventually (B.coordinate_dist x hT hxt hε)).and
      (eventually_all.mpr hδ)))))).exists
  let r := B.scale (φ i)
  let p := B.sample (φ i)
  have hr : 0 < r := B.pos _
  let P := fun y => u i y - ∑ j, (c j * (dist (p (a j)) y/r - A)^2 +
    b j * (dist (p (a j)) y/r - A))
  have hP : Continuous P := by unfold P; fun_prop
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall (p x) (r*R)).exists_isMaxOn
    (nonempty_closedBall.mpr (mul_pos hr hR).le) hP.continuousOn
  have hy' : dist y (p x) ≤ r*R := mem_closedBall.mp hy
  have hcenter : dist (B.center (φ i)) (p x) ≤ r * (2+‖x‖) := hb
  have hinside : y ∈ B.sourceBall (φ i) 0 L := by
    change dist y (B.center (φ i)) < r * L
    rw [dist_comm] at hcenter
    unfold L
    linarith only [dist_triangle y (p x) (B.center (φ i)),hcenter,hy',hr]
  have hbig : y ∈ B.sourceBall (φ i) 0 T :=
    ball_subset_ball (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA.le) hr.le) hinside
  let z := B.coordinates (φ i) y
  let q := fun j => dist (p (a j)) y / r - A
  let w := fun j => dist (p (a j)) (p x) / r - A
  have hd : |dist y (p x)/r - dist z x| ≤ ε := hx'' y hbig
  refine ⟨z,q,w,?_,?_,?_,?_,?_⟩
  · have hsr : dist y (p x)/r ≤ R := (div_le_iff₀ hr).mpr (by rwa [mul_comm])
    linarith only [(abs_le.mp hd).1, hsr]
  · intro j
    unfold q
    rw [sub_sub_sub_cancel_right,dist_comm (p _)]
    exact hj j y hbig
  · intro j
    have hh := he.distortion (a j) x (by rw [dist_zero_right]; exact ha j)
      (by rw [dist_zero_right]; exact hxt)
    have hax : dist (a j) x = A := by
      simp [a,norm_smul,abs_of_pos hA,hv]
    rw [hax] at hh
    exact hh
  · have hM : P (p x) ≤ P y := hmax (mem_closedBall_self (mul_pos hr hR).le)
    change u i (p x) - (∑ j, (c j * w j ^ 2 + b j * w j)) ≤
      u i y - (∑ j, (c j * q j ^ 2 + b j * q j)) at hM
    have hs : dist (u i y) (F z) < ε := hi y hinside
    have hs' : dist (u i (p x)) (F x) < ε := hx'
    rw [Real.dist_eq] at hs hs'
    linarith only [hM,(abs_lt.mp hs).2,(abs_lt.mp hs').1]
  · intro hsmall hfar hpos
    have hb' : y ∈ ball (p x) (r*R) := by
      rw [mem_ball,mul_comm,← div_lt_iff₀ hr]
      linarith only [hsmall,(abs_le.mp hd).2]
    apply hc i ι (fun j => p (a j)) c b A r y hA hr _ hpos
    · exact hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hb') ball_subset_closedBall)
    · simpa only [q,sub_add_cancel] using hfar

end BlowDown
end KahlerRigidity.CheegerColding
