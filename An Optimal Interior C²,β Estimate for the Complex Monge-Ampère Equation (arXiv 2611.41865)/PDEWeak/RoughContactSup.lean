import PDEWeak.RoughContactPropositions

/-!
# The coefficient of the unit ball contact estimate

The upper value of the density root in the trace argument can be taken
to be the supremum of its precise representative on the open unit ball.
At a boundary point, a fixed positive fraction of each small ball lies
inside. The lower bound for the ball mean and upper semicontinuity
therefore exclude an upward jump from the interior.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} {o x : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {m L G K θ α t : ℝ}
local notation "X" => ComplexModel n

private theorem inward_ball (hx : x ∈ closedBall o 1) :
    let B := ball ((1/2 : ℝ) • (o-x)) (1/2)
    B ⊆ closedBall (0:X) 1 ∧
      ∀ s ∈ Ioo (0:ℝ) 1, ∀ y ∈ B, x + s • y ∈ ball o 1 := by
  have hx' : ‖x-o‖ ≤ 1 := by rw [← dist_eq_norm]; exact hx
  let p := (1/2 : ℝ) • (o-x)
  have hp : ‖p‖ ≤ 1/2 := by
    rw [show p = (1/2 : ℝ) • (o-x) from rfl,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),norm_sub_rev]
    exact mul_le_of_le_one_right (by norm_num) hx'
  constructor
  · intro y hy
    have hy' : dist y p < 1/2 := hy
    apply mem_closedBall.mpr
    linarith [dist_triangle y p 0,dist_zero_right p]
  intro s hs y hy
  have hy' : ‖y-p‖ < 1/2 := by rw [← dist_eq_norm]; exact hy
  rw [mem_ball,dist_eq_norm,show x + s • y - o =
    (1-s/2) • (x-o) + s • (y-p) by unfold p; module]
  apply (norm_add_le _ _).trans_lt
  have h0 : 0 ≤ 1-s/2 := by linarith [hs.2]
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h0,Real.norm_of_nonneg hs.1.le]
  linarith only [mul_le_of_le_one_right h0 hx',mul_lt_mul_of_pos_left hy' hs.1]

/-- An upper bound on the open ball extends to its boundary for the
precise representative. No continuity across the sphere is assumed. -/
theorem representative_closed_le [NeZero n] (d : Data o g m L) (hm : 0 < m)
    (hG : ∀ z ∈ ball o 1, representative o g L z ≤ G) (hx : x ∈ closedBall o 1) :
    representative o g L x ≤ G := by
  let v := representative o g L
  let B := ball ((1/2 : ℝ) • (o-x)) (1/2)
  let U := closedBall (0:X) 1
  have hx' : x ∈ ball o 2 := closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hx
  obtain ⟨hB,hdir⟩ := inward_ball hx
  change B ⊆ U at hB
  by_contra! hgt
  change G < v x at hgt
  let q := B.indicator (fun _ => v x - G)
  let ε := ⨍ y in U, q y
  have hq : IntegrableOn q U volume :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)).integrableOn
  have hε : 0 < ε := by
    have hU : 0 < volume.real U := ENNReal.toReal_pos
      (measure_closedBall_pos volume (0:X) zero_lt_one).ne' measure_closedBall_lt_top.ne
    have hb : 0 < volume.real B := ENNReal.toReal_pos
      (measure_ball_pos volume _ (by norm_num : (0:ℝ) < 1/2)).ne' measure_ball_lt_top.ne
    rw [show ε = ⨍ y in U, q y from rfl,setAverage_eq,show q = B.indicator
      (fun _ => v x - G) from rfl,setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr hB,setIntegral_const,smul_eq_mul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hU) (mul_pos hb (sub_pos.mpr hgt))
  have hu : ∀ᶠ z in 𝓝 x, v z < v x + ε/2 := d.usc hx' _ (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), L*s^2/(2*((Module.finrank ℝ X:ℝ)+2)) < ε/2 := by
    have hc : Continuous (fun s : ℝ => L*s^2/(2*((Module.finrank ℝ X:ℝ)+2))) := by fun_prop
    exact ((hc.continuousAt (x := 0)).continuousWithinAt).eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  have hex : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 1 ∧ s < r ∧
      L*s^2/(2*((Module.finrank ℝ X:ℝ)+2)) < ε/2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT hr,he] with s hs hs' he'
    exact ⟨hs,hs'.2,he'⟩
  obtain ⟨s,hs,hsr,hsmall⟩ := hex.exists
  have hin : dist x o + s < 2 := by linarith [mem_closedBall.mp hx,hs.2]
  have hmem (y : X) (hy : y ∈ U) : x+s • y ∈ closedBall x s := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_right hs.1.le (mem_closedBall_zero_iff.mp hy)
  have hb (y : X) (hy : y ∈ U) : v (x+s • y) ≤ v x + ε/2 := by
    exact (show v (x+s • y) < v x + ε/2 from hr' (closedBall_subset_ball hsr (hmem y hy))).le
  have hi : IntegrableOn (fun y : X => v (x+s • y)) U volume := by
    apply IntegrableOn.of_bound measure_closedBall_lt_top
      (d.measurable.comp (show Continuous (fun y : X => x+s • y) by fun_prop).measurable).aestronglyMeasurable
      (v x + ε/2)
    apply ae_restrict_of_forall_mem measurableSet_closedBall
    intro y hy
    have hpos : 0 ≤ v (x+s • y) := hm.le.trans (d.pointwise (contained hin (hmem y hy)))
    change ‖v (x+s • y)‖ ≤ _
    rw [Real.norm_of_nonneg hpos]
    exact hb y hy
  obtain ⟨y,hy,hmean⟩ := exists_setAverage_le (measure_closedBall_pos volume (0:X) zero_lt_one).ne'
    measure_closedBall_lt_top.ne (hi.add hq)
  have hupper : v (x+s • y) + q y ≤ v x + ε/2 := by
    by_cases hy' : y ∈ B
    · rw [show q y = v x-G from indicator_of_mem hy' _]
      have hv : v (x+s • y) ≤ G := hG _ (hdir s hs y hy')
      linarith
    rw [show q y = 0 from indicator_of_notMem hy' _,add_zero]
    exact hb y hy
  have hsum : ballMean v s x + ε ≤ v x + ε/2 := by
    apply le_trans _ hupper
    apply le_trans _ hmean
    unfold ballMean ε
    simp only [setAverage_eq,Pi.add_apply]
    rw [integral_add hi hq,smul_add]
  have hl : v x - L*s^2/(2*((Module.finrank ℝ X:ℝ)+2)) ≤ ballMean v s x :=
    d.ball_lower hs.1 hin
  linarith

/-- Use the actual open-ball supremum for the root bound. The mass on
the larger ball is used solely to justify finiteness and integrability. -/
theorem root_unit_sup [NeZero n] (d : Data o g m L) (hm : 0 < m) :
    RootBound o (representative o g L) m (sSup (representative o g L '' ball o 1))
      2 (Rough.correction n L) := by
  have h := root_unit d hm (le_refl _)
  have hb : BddAbove (representative o g L '' ball o 1) := by
    refine ⟨max 1 (rootUpper n (1/2) L (∫ z in ball o 2, g z)),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (h.values z (ball_subset_closedBall hz)).2
  refine ⟨fun x hx => ⟨(h.values x hx).1,?_⟩,h.lower⟩
  exact representative_closed_le d hm (fun z hz => le_csSup hb (mem_image_of_mem _ hz)) hx

private theorem unit_sup_bound (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ < 1)
    (hs : BTSolution (interiorBall o) u f) (grad : GradientBound u (ball o 2) α K)
    (hf : IntegrableOn f (ball o 2) volume)
    (hflo : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (hsup : sSup (representative o (root f) L '' ball o 1) ≤ G)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    error u (green u) t o ≤ θ * sSup (error u (green u) t '' ball o 1) +
      ((max 1 ((n:ℝ)*K))^(2*((n:ℝ)-1)^2/(2-(n:ℝ)*(1-α))) *
        cost n (1-α) m G (Rough.correction n L) 1 (min 1 (m^n)) θ)*t^2 := by
  let _ : NeZero n := ⟨by omega⟩
  have hpos := alpha_positive hn hα
  obtain ⟨v,hv,he⟩ := extend hpos grad
  have s := prepare hv hn hpos hm hL (hs.congr_potential he)
    (gradient_congr isOpen_ball he grad) hf hflo hl (le_refl _)
  have d := (density_root_data hf hs.nonnegative hflo hL hl).1
  have h := root_unit_sup d hm
  have hb : RootBound o (representative o (root f) L) m G 2 (Rough.correction n L) :=
    ⟨fun z hz => ⟨(h.values z hz).1, (h.values z hz).2.trans hsup⟩, h.lower⟩
  have ho := mem_closedBall_self (x := o) zero_le_one
  have hG := hm.trans_le ((s.floor o ho).trans (hb.values o ho).2)
  have hK := le_max_left 1 ((n:ℝ)*K)
  have P := bounds hn hα hα1 hm hG (Rough.correction_nonneg n hL) hK
  have heq := error_eq he ht ht'
  rw [heq ho, (heq.mono ball_subset_closedBall).image_eq]
  have hc := (P.scales s.laws s.grad hb).cont t ht ht'
  apply (P.unit s.laws s.grad hb s.floor hθ hθ' ht ht' (le_open_sup one_pos hc)).trans
  have hκ : 0 < min 1 (m^n) := by positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (cost_power hn P.parameters.nonneg P.parameters.gap hK hκ hθ) (sq_nonneg t))

/-- The explicit dependence in the unit ball estimate, with G equal to
the supremum of the precise representative on the open unit ball. -/
theorem unitBallConstantDependence (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hθ' : θ < 1)
    (hs : BTSolution (interiorBall o) u f) (grad : GradientBound u (ball o 2) α K)
    (hf : IntegrableOn f (ball o 2) volume)
    (hflo : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (ht : 0 < t) (ht' : t ≤ 1/2) :
    let G := sSup (representative o (root f) L '' ball o 1)
    error u (green u) t o ≤ θ * sSup (error u (green u) t '' ball o 1) +
      ((max 1 ((n:ℝ)*K))^(2*((n:ℝ)-1)^2/(2-(n:ℝ)*(1-α))) *
        cost n (1-α) m G (Rough.correction n L) 1 (min 1 (m^n)) θ)*t^2 :=
  unit_sup_bound hn hα hα1 hm hL hθ hθ' hs grad hf hflo hl le_rfl ht ht'

/-- Uniform version of Proposition 4.1. The coefficient is chosen before
the gradient bound, the centre and the solution. -/
theorem proposition_4_1_sup (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hm : 0 < m)
    (hL : 0 ≤ L) (G : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (o : X) (u f : X → ℝ),
      BTSolution (interiorBall o) u f → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      sSup (representative o (root f) L '' ball o 1) ≤ G → ∀ t, 0 < t → t ≤ 1/2 →
      error u (green u) t o ≤ θ * sSup (error u (green u) t '' ball o 1) +
        ((max 1 ((n:ℝ)*K))^(2*((n:ℝ)-1)^2/(2-(n:ℝ)*(1-α))) * C)*t^2 := by
  have hG : 0 < max 1 G := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨cost n (1-α) m (max 1 G) (Rough.correction n L) 1 (min 1 (m^n)) θ,?_,?_⟩
  · simpa using (bounds hn hα hα1 hm hG (Rough.correction_nonneg n hL) le_rfl).cost_pos hθ
  intro K o u f hs grad hf hflo hl hsup t ht ht'
  exact unit_sup_bound hn hα hα1 hm hL hθ hθ' hs grad hf hflo hl
    (hsup.trans (le_max_right _ _)) ht ht'

end PDEWeak.RoughContact
