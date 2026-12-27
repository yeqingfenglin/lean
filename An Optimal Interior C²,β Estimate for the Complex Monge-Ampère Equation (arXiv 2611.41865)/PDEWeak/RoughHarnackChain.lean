import PDEWeak.RoughHarnackQuarter

/-!
# Propagating first moments between overlapping balls

The initial estimate on quarter balls propagates along a segment by
four bisections. A fixed finite cover of the unit ball then gives the
required average over the full half ball, with no decrease in the
allowed range of radii.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter Metric MeasureTheory Set InnerProductSpace KEBall
open scoped ContDiff ENNReal Gradient Topology RealInnerProductSpace
noncomputable section
namespace PDEWeak.RoughHarnack
variable {n : ℕ} {c K S R : ℝ}
local notation "X" => E n

variable {Ω : Set (E n)} {A : E n → E n →L[ℝ] E n} {u : E n → ℝ}
  {x p q : E n} {C : ℝ}

theorem Super.mono (h : Super Ω A u) {s : Set X} (hs : s ⊆ Ω) :
    Super s A u := by
  intro φ hφ hφc hφs hpos
  have hh := h φ hφ hφc (hφs.trans hs) hpos
  have he {z : X} (hz : z ∉ s) : ⟪A z (∇ u z), ∇ φ z⟫ = 0 := by
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hφs z) hz),map_zero,inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => he (mt (@hs z) hz))] at hh
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => he hz)]

theorem vol_pos (p : X) (hR : 0 < R) : 0 < volume.real (ball p R) :=
  ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume p hR)) measure_ball_lt_top.ne

theorem integrable_ball (hu : Continuous u) (p : X) (R : ℝ) :
    IntegrableOn u (ball p R) :=
  (hu.continuousOn.integrableOn_compact (isCompact_closedBall p R)).mono_set ball_subset_closedBall

private theorem in_double (hp : p ∈ closedBall x R) : ball p R ⊆ ball x (2*R) := by
  intro z hz
  exact mem_ball.mpr (by linarith [dist_triangle z p x,mem_ball.mp hz,mem_closedBall.mp hp])

private theorem overlap (hR : 0 < R) (hC : 0 ≤ C) (hu : Continuous u)
    (hpos : ∀ z ∈ ball x (2*R), 0 < u z)
    (hto : ∀ p ∈ closedBall x R, ∀ z ∈ ball p (R/4),
      (∫ y in ball p (R/4), u y) ≤ R^(2*n) * (C * u z))
    (hp : p ∈ closedBall x R) (hq : q ∈ closedBall x R) (hd : dist p q ≤ R/8) :
    (∫ z in ball p (R/4), u z) ≤
      (C / ((1/8:ℝ)^(2*n) * volume.real (ball (0:X) 1))) * ∫ z in ball q (R/4), u z := by
  let I := ∫ y in ball p (R/4), u y
  have hle : ∀ z ∈ ball q (R/8), I ≤ (R^(2*n)*C) * u z := by
    intro z hz
    rw [mul_assoc]
    exact hto p hp z (mem_ball.mpr (by linarith [dist_triangle_right z p q,mem_ball.mp hz]))
  have hi := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    ((integrable_ball hu q (R/8)).const_mul (R^(2*n)*C)) measurableSet_ball hle
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,ball_volume _ (by positivity)] at hi
  have hin : ball q (R/4) ⊆ ball x (2*R) :=
    (ball_subset_ball (by linarith : R/4 ≤ R)).trans (in_double hq)
  have hsub := setIntegral_mono_set (integrable_ball hu q (R/4))
    (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        exact (hpos _ (hin hz)).le)
    ((ball_subset_ball (by linarith : R/8 ≤ R/4)).eventuallyLE)
  have hj := hi.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  have hV := vol_pos (0:X) zero_lt_one
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^(2*n))
  rw [show R/8 = R*(1/8) by ring,mul_pow] at hj
  unfold I at hj
  linarith only [hj]

private theorem chain {D : ℝ} (hD : 0 ≤ D) (I : X → ℝ)
    (step : ∀ p ∈ closedBall x R, ∀ q ∈ closedBall x R, dist p q ≤ R/8 → I p ≤ D*I q)
    (k : ℕ) : ∀ p ∈ closedBall x R, ∀ q ∈ closedBall x R, dist p q ≤ 2^k*(R/8) →
    I p ≤ D^(2^k:ℕ)*I q := by
  induction k with
  | zero =>
    intro p hp q hq hd
    rw [pow_zero,one_mul] at hd
    simpa using step p hp q hq hd
  | succ k ih =>
    intro p hp q hq hd
    have hz := (convex_closedBall x R).midpoint_mem hp hq
    rw [pow_succ] at hd
    have hi := ih _ hp _ hz (by rw [dist_left_midpoint,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith)
    have hj := ih _ hz _ hq (by rw [dist_midpoint_right,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith)
    refine (hi.trans (mul_le_mul_of_nonneg_left hj (by positivity))).trans_eq ?_
    rw [pow_succ, mul_two, pow_add,mul_assoc]

private theorem finite_cover (n : ℕ) :
    ∃ F : Finset (closedBall (0:E n) 1), ∀ x : E n, ∀ R : ℝ, 0 < R →
      ∀ y ∈ ball x R, ∃ i ∈ F, y ∈ ball (x + R • i.val) (R/4) := by
  let B := closedBall (0 : E n) 1
  obtain ⟨F,hF⟩ := (isCompact_closedBall (0:E n) 1).elim_finite_subcover
    (fun i : B => ball i.val (1/4)) (fun _ => isOpen_ball) (fun y hy =>
      mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (by norm_num)⟩)
  refine ⟨F,?_⟩
  intro x R hR y hy
  have ht : R⁻¹ • (y-x) ∈ B := by
    rw [show B = closedBall (0:E n) 1 from rfl,mem_closedBall_zero_iff,
      norm_smul,Real.norm_of_nonneg (inv_pos.mpr hR).le,inv_mul_le_iff₀ hR,← dist_eq_norm,mul_one]
    exact (mem_ball.mp hy).le
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hF ht)
  obtain ⟨hi,hz⟩ := mem_iUnion.mp hi
  have hd := mul_lt_mul_of_pos_left (mem_ball.mp hz) hR
  rw [← Real.norm_of_nonneg hR.le,← dist_smul₀,Real.norm_of_nonneg hR.le,
    smul_inv_smul₀ hR.ne',show R*(1/4) = R/4 by ring] at hd
  refine ⟨i,hi,?_⟩
  rw [mem_ball,dist_eq_norm,← sub_sub]
  rwa [dist_eq_norm] at hd

private theorem cover_bound {ι : Type} (F : Finset ι) (p : ι → X)
    (hcov : ∀ z ∈ ball x R, ∃ i ∈ F, z ∈ ball (p i) (R/4))
    (hu : Continuous u) (hR : 0 < R) (hpos : ∀ z ∈ ball x (2*R), 0 < u z)
    (hp : ∀ i, p i ∈ closedBall x R)
    (hb : ∀ i, (∫ z in ball (p i) (R/4), u z) ≤ C) :
    (∫ z in ball x R, u z) ≤ (F.card:ℝ) * C := by
  let g (i : ι) := (ball (p i) (R/4)).indicator u
  have hi (i : ι) (_ : i ∈ F) : Integrable (g i) (volume.restrict (ball x R)) :=
    (integrable_ball hu _ _).indicator measurableSet_ball
  have hpt (z : X) (hz : z ∈ ball x R) : u z ≤ ∑ i ∈ F, g i z := by
    obtain ⟨i,hi,hz'⟩ := hcov z hz
    have hz0 := (hpos _ (ball_subset_ball (by linarith : R ≤ 2*R) hz)).le
    have hg (j : ι) (_ : j ∈ F) : 0 ≤ g j z := by
      simp only [g,indicator]
      split <;> simp [hz0]
    exact (indicator_of_mem hz' u).symm.le.trans (Finset.single_le_sum hg hi)
  refine (setIntegral_mono_on (integrable_ball hu _ _) (integrable_finsetSum F hi)
    measurableSet_ball hpt).trans ?_
  rw [integral_finsetSum F hi, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold g
  rw [setIntegral_indicator measurableSet_ball]
  apply le_trans _ (hb i)
  apply setIntegral_mono_set (integrable_ball hu _ _) _ inter_subset_right.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact (hpos z (in_double (hp i) (ball_subset_ball (by linarith : R/4 ≤ R) hz))).le

theorem full (hn : 2 ≤ n) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (A : X → X →L[ℝ] X) (u : X → ℝ) (x : X) (R : ℝ),
      0 < R → Elliptic (ball x (2*R)) A c K → ContDiff ℝ 1 u →
      Super (ball x (2*R)) A u → (∀ z ∈ ball x (2*R), 0 < u z) →
      ∀ y ∈ ball x (R/2), (⨍ z in ball x R, u z) ≤ H * u y := by
  obtain ⟨C,hC,h⟩ := quarter hn hc hK
  obtain ⟨F,hF⟩ := finite_cover n
  let V := volume.real (ball (0:X) 1)
  have hV : 0 < V := vol_pos _ zero_lt_one
  let D := C / ((1/8:ℝ)^(2*n) * V)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(F.card:ℝ) * D^16 * C / V,by positivity,?_⟩
  intro A u x R hR hA hu hs hp y hy
  have hto (p : X) (hpx : p ∈ closedBall x R) :=
    h A u p R hR (hA.mono (in_double hpx)) hu (hs.mono (in_double hpx))
      (fun z hz => hp z (in_double hpx hz))
  let I (p : X) := ∫ z in ball p (R/4), u z
  have hstep : ∀ p ∈ closedBall x R, ∀ q ∈ closedBall x R, dist p q ≤ R/8 → I p ≤ D*I q :=
    fun _ hp' _ hq' hd => overlap hR hC hu.continuous hp hto hp' hq' hd
  have hy' : y ∈ closedBall x R := mem_closedBall.mpr (by linarith [mem_ball.mp hy])
  let p (i : closedBall (0:X) 1) := x + R • i.val
  have hp' (i : closedBall (0:X) 1) : p i ∈ closedBall x R := by
    unfold p
    rw [mem_closedBall, dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_closedBall_zero_iff.mp i.property)
  have hb (i : closedBall (0:X) 1) : I (p i) ≤ D^16 * (R^(2*n) * (C*u y)) := by
    have hi := chain hD I hstep 4 _ (hp' i) _ hy' (by
      linarith [mem_closedBall.mp (hp' i),mem_ball.mp hy,dist_triangle_right (p i) y x])
    exact hi.trans (mul_le_mul_of_nonneg_left
      (hto _ hy' y (mem_ball_self (by positivity))) (by positivity))
  have hall := cover_bound F p (hF x R hR) hu.continuous hR hp hp' hb
  rw [setAverage_eq,smul_eq_mul,ball_volume _ hR]
  change (R^(2*n)*V)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hall.trans_eq (by field_simp)

end PDEWeak.RoughHarnack
