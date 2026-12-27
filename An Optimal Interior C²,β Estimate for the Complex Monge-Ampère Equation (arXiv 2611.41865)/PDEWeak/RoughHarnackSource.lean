import PDEWeak.RoughHarnackChain

/-!
# The quadratic source correction and the supremum on the inner ball

Use a positive supersolution obtained by subtracting the corrected
subsolution from a constant. The extra term R² gives strict positivity
without a separate limiting argument.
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

open InteriorCMA.Annuli
variable {A : E n → E n →L[ℝ] E n} {u v : E n → ℝ} {x o : E n}

private theorem extend (hu : ContDiffOn ℝ 1 u (ball o (3/2)))
    (hx : x ∈ ball o 1) (hR : 0 < R) (hR' : R ≤ 1/8) :
    ∃ w : X → ℝ, ContDiff ℝ 1 w ∧ EqOn w u (ball x (2*R)) := by
  let r := ((1:ℝ)/4 + (3/2-dist x o))/2
  have hx' := mem_ball.mp hx
  have h₁ : 2*R < r := by unfold r; linarith
  have h₂ : r + dist x o < 3/2 := by unfold r; linarith
  let φ : ContDiffBump x := ⟨2*R,r,by positivity,h₁⟩
  refine ⟨fun z => φ z * u z,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ ball o (3/2)
    · exact φ.contDiff.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hz))
    have hd : r < dist z x := by
      rw [mem_ball,not_lt] at hz
      linarith [dist_triangle z x o]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto z).eventually
      (lt_mem_nhds hd)] with y hy
    change r < dist y x at hy
    exact (congrArg (· * u y) (φ.zero_of_le_dist hy.le)).trans (zero_mul _)
  intro y hy
  change φ y * u y = u y
  rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]

private theorem local_full (hn : 2 ≤ n) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (A : X → X →L[ℝ] X) (u : X → ℝ) (o x : X) (R : ℝ),
      x ∈ ball o 1 → 0 < R → R ≤ 1/8 →
      Elliptic (ball o (3/2)) A c K → ContDiffOn ℝ 1 u (ball o (3/2)) →
      Super (ball o (3/2)) A u → (∀ z ∈ ball x (2*R), 0 < u z) →
      ∀ y ∈ ball x (R/2), (⨍ z in ball x R, u z) ≤ H * u y := by
  obtain ⟨H,hH,h⟩ := full hn hc hK
  refine ⟨H,hH,?_⟩
  intro A u o x R hx hR hR' hA hu hs hp y hy
  have hi : ball x (2*R) ⊆ ball o (3/2) := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z x o,mem_ball.mp hx,mem_ball.mp hz])
  obtain ⟨w,hw,he⟩ := extend hu hx hR hR'
  have hs' : Super (ball x (2*R)) A w := by
    intro φ hφ hC hT hnonneg
    refine (hs.mono hi φ hφ hC hT hnonneg).trans_eq ?_
    apply setIntegral_congr_fun measurableSet_ball
    intro z hz
    have hf : w =ᶠ[𝓝 z] u := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    simp only [gradient,hf.fderiv_eq (𝕜 := ℝ)]
  have ht := h A w x R hR (hA.mono hi) hw hs' (fun z hz => (hp z hz).trans_eq (he hz).symm) y hy
  rw [he (ball_subset_ball (by linarith : R/2 ≤ 2*R) hy)] at ht
  refine le_trans (le_of_eq ?_) ht
  exact setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun z hz =>
    (he (ball_subset_ball (by linarith : R ≤ 2*R) hz)).symm)

private theorem corrected_super (h : Corrected (ball o (3/2)) v A c K S)
    (x : X) (M : ℝ) : Super (ball o (3/2)) A (fun z => M - (v z + S*‖z-x‖^2)) := by
  intro φ hφ hC hT hpos
  have hq (z : X) : ∇ (fun z => M - (v z + S*‖z-x‖^2)) z =
      -∇ (fun z => v z + S*‖z-x‖^2) z := by
    unfold gradient
    rw [fderiv_const_sub,map_neg]
  simp only [hq,map_neg,inner_neg_left,integral_neg,neg_nonneg]
  exact h.sub x φ hφ hC hT hpos

private theorem upper_data (hv : ContDiffOn ℝ 1 v (ball o (3/2)))
    (hx : x ∈ ball o 1) (hR : 0 < R) (hR' : R ≤ 1/8) :
    (∀ y ∈ ball x (2*R), v y ≤ upper v x (2*R)) ∧
    upper v x (R/2) ≤ upper v x (2*R) := by
  have hi : closedBall x (2*R) ⊆ ball o (3/2) := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z x o,mem_ball.mp hx,mem_closedBall.mp hz])
  have hb : BddAbove (v '' ball x (2*R)) :=
    ((isCompact_closedBall x _).image_of_continuousOn (hv.continuousOn.mono hi)).bddAbove.mono
      (image_mono ball_subset_closedBall)
  have h (z : X) (hz : z ∈ ball x (2*R)) : v z ≤ upper v x (2*R) :=
    le_csSup hb (mem_image_of_mem v hz)
  refine ⟨h,csSup_le ⟨v x,mem_image_of_mem v (mem_ball_self (half_pos hR))⟩ ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact h z (ball_subset_ball (by linarith : R/2 ≤ 2*R) hz)

theorem real_estimate (hn : 2 ≤ n) (hc : 0 < c) (hK : 0 ≤ K) (hS : 0 ≤ S) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (o : X) (v : X → ℝ) (A : X → X →L[ℝ] X),
      Corrected (ball o (3/2)) v A c K S →
      ∀ x ∈ ball o 1, WeakHarnack v x H := by
  obtain ⟨C,hC,h⟩ := local_full hn hc hK
  have hC' : 0 < C+1 := by positivity
  refine ⟨(C+1)*(1+4*S),by positivity,?_⟩
  intro o v A hv x hx R hR hR'
  have hi : closedBall x R ⊆ ball o (3/2) := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z x o,mem_ball.mp hx,mem_closedBall.mp hz])
  let M := upper v x (2*R)
  let B := M + (1+4*S)*R^2
  let w (z : X) := B - (v z + S * ‖z-x‖^2)
  have hw : ContDiffOn ℝ 1 w (ball o (3/2)) :=
    contDiffOn_const.sub (hv.regular.add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
        (contDiff_id.sub contDiff_const))).contDiffOn)
  obtain ⟨hu,hm⟩ := upper_data hv.regular hx hR hR'
  have hb (z : X) (hz : z ∈ ball x (2*R)) : M-v z < w z := by
    have hd : ‖z-x‖^2 ≤ (2*R)^2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (mem_ball.mp hz).le _
    unfold w B
    linarith only [mul_le_mul_of_nonneg_left hd hS,sq_pos_of_pos hR]
  have hp (z : X) (hz : z ∈ ball x (2*R)) : 0 < w z :=
    (sub_nonneg.mpr (hu z hz)).trans_lt (hb z hz)
  have hcomp := h A w o x R hx hR hR' hv.elliptic hw (corrected_super hv x B) hp
  let I := ⨍ z in ball x R, M-v z
  have hiw : I ≤ ⨍ z in ball x R, w z := by
    have hi₁ : IntegrableOn (fun z => M - v z) (ball x R) :=
      ((continuousOn_const.sub (hv.regular.continuousOn.mono hi)).integrableOn_compact
        (isCompact_closedBall x R)).mono_set ball_subset_closedBall
    have hi₂ : IntegrableOn w (ball x R) :=
      ((hw.continuousOn.mono hi).integrableOn_compact
        (isCompact_closedBall x R)).mono_set ball_subset_closedBall
    unfold I
    rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hi₁ hi₂ measurableSet_ball
      (fun z hz => (hb z (ball_subset_ball (by linarith : R ≤ 2*R) hz)).le)) (by positivity)
  have hbound : upper v x (R/2) ≤ B - I/(C+1) := by
    apply csSup_le ⟨v x,mem_image_of_mem v (mem_ball_self (half_pos hR))⟩
    rintro _ ⟨y,hy,rfl⟩
    have hy' := ball_subset_ball (by linarith : R/2 ≤ 2*R) hy
    rw [le_sub_comm,div_le_iff₀ hC',mul_comm]
    apply (hiw.trans (hcomp y hy)).trans
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (sub_le_sub_left (le_add_of_nonneg_right (by positivity : 0 ≤ S*‖y-x‖^2)) B)
      (hp y hy').le hC'.le
  have hlast := (div_le_iff₀ hC').mp (le_sub_comm.mp hbound)
  refine hlast.trans ?_
  rw [mul_comm _ (C+1),mul_assoc (C+1)]
  apply mul_le_mul_of_nonneg_left _ hC'.le
  unfold B M
  linarith only [mul_nonneg hS (sub_nonneg.mpr hm)]

end PDEWeak.RoughHarnack
