import KahlerRigidity.AtlasInverseConvolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local orientation and positivity of signed averages

A smooth open homeomorphism has regular points of only one orientation
over a ball. We deduce this from conservation of signed mass by testing
on a bump small enough to see each of two regular points separately.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff

namespace KahlerRigidity.AtlasInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {e : OpenPartialHomeomorph E E} {G : E → ℂ} {ρ : E → ℝ} {m : ℕ}

variable {o z x : E} {r δ : ℝ}

structure Bump (ρ : E → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ t, 0 ≤ ρ t
  pos : 0 < ρ 0
  vanishes : ∀ t, δ ≤ ‖t‖ → ρ t = 0

theorem exists_bump (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] (hδ : 0 < δ) : ∃ ρ : E → ℝ, Bump ρ δ := by
  obtain ⟨g,hg,hg',hg''⟩ := (isOpen_ball (x:=(0:E)) (ε:=δ)).exists_contDiff_support_eq (n:=⊤)
  have hnn (t : E) := (hg'' (mem_range_self t)).1
  refine ⟨g,hg',hnn,lt_of_le_of_ne (hnn _) (Ne.symm ?_),?_⟩
  · change (0:E) ∈ support g
    rw [hg]
    exact mem_ball_self hδ
  intro t ht
  by_contra hne
  have : t ∈ support g := hne
  rw [hg, mem_ball, dist_zero_right] at this
  exact ht.not_gt this

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace RealPair

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem local_sign (h : RealPair e G) (hx : x ∈ e.source)
    {c : ℝ} (hpos : 0 < c * jac e x) :
    ∃ ε > 0, ∀ y ∈ e.source, dist (e y) (e x) < ε → 0 ≤ c * jac e y := by
  have hc : ContinuousAt (fun z => c * jac e (e.symm z)) (e x) := by
    have hp' : ContinuousAt (jac e) (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact h.continuousAt_jac hx
    exact continuousAt_const.mul (hp'.comp (e.symm.continuousAt (e.map_source hx)))
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually (lt_mem_nhds (by simpa [e.left_inv hx] using hpos : 0 <
      (fun z => c * jac e (e.symm z)) (e x))))
  refine ⟨ε,hε,fun y hy hy' => ?_⟩
  have hp : 0 < c * jac e (e.symm (e y)) := hs (mem_ball.mpr hy')
  rw [e.left_inv hy] at hp
  exact hp.le

private theorem mass_pos (a : Window e o r) (h : RealPair e G) (hρ : Bump ρ δ)
    (hx : x ∈ e.source) (hz : e x ∈ ball o r)
    {c : ℝ} (hpos : 0 < c * jac e x)
    (hs : ∀ y ∈ region e o r, dist (e y) (e x) < δ → 0 ≤ c * jac e y) :
    0 < c * mass μ e ρ (region e o r) (e x) := by
  have hi : Integrable (weight e ρ (e x)) (μ.restrict (region e o r)) :=
    h.weight_int hρ.smooth a.compact a.source _
  have hn : 0 ≤ᵐ[μ.restrict (region e o r)] fun y => c * weight e ρ (e x) y := by
    filter_upwards [ae_restrict_mem a.compact.measurableSet] with y hy
    change 0 ≤ c * (ρ (e x - e y) * jac e y)
    rw [mul_left_comm]
    by_cases hd : dist (e y) (e x) < δ
    · exact mul_nonneg (hρ.nonneg _) (hs y hy hd)
    rw [dist_comm,dist_eq_norm] at hd
    simp [hρ.vanishes _ (le_of_not_gt hd)]
  unfold mass
  rw [← integral_const_mul, setIntegral_pos_iff_support_of_nonneg_ae hn (hi.const_mul c)]
  apply Measure.measure_pos_of_mem_nhds μ (x:=x)
  refine inter_mem ?_ (a.nhds hx hz)
  have hc : ContinuousAt (fun y => c * weight e ρ (e x) y) x :=
    continuousAt_const.mul (h.continuousAt_weight hρ.smooth _ hx)
  exact hc.eventually_ne (y:=0) (by
    change c * (ρ (e x - e x) * jac e x) ≠ 0
    rw [sub_self,mul_left_comm]
    exact (mul_pos hρ.pos hpos).ne')

/-- A single orientation multiplier makes the Jacobian nonnegative
over the inner ball, and strictly positive at a regular point. -/
theorem orientation (b : Module.Basis (Fin (m+1)) ℝ E)
    (a : Window e o r) (h : RealPair e G) :
    ∃ c : ℝ, (∀ y ∈ e.source, e y ∈ ball o r → 0 ≤ c * jac e y) ∧
      ∃ x ∈ e.source, e x ∈ ball o r ∧ 0 < c * jac e x := by
  have ho := a.target (mem_ball_self a.pos)
  have he := e.map_target ho
  have hz : e (e.symm o) ∈ ball o r := by rw [e.right_inv ho]; exact mem_ball_self a.pos
  obtain ⟨x,⟨hx,hj⟩,hx'⟩ := ((h.regular_frequently he).and_eventually
    ((e.continuousAt he).eventually (isOpen_ball.eventually_mem hz))).exists
  let c := jac e x
  have hpos : 0 < c * jac e x := mul_self_pos.mpr hj
  refine ⟨c,?_,x,hx,hx',hpos⟩
  intro y hy hy'
  by_contra! hn
  have hneg : 0 < (-c) * jac e y := by rw [neg_mul]; exact neg_pos.mpr hn
  obtain ⟨ε,hε,hxε⟩ := h.local_sign hx hpos
  obtain ⟨η,hη,hyη⟩ := h.local_sign hy hneg
  obtain ⟨g,hg⟩ := exists_bump E (lt_min a.pos (lt_min hε hη))
  let ν : Measure E := Measure.addHaar
  have h₁ := h.mass_pos (μ:=ν) a hg hx hx' hpos
    (fun u hu hu' => hxε u (a.source hu) (lt_of_lt_of_le hu'
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have h₂ := h.mass_pos (μ:=ν) a hg hy hy' hneg
    (fun u hu hu' => hyη u (a.source hu) (lt_of_lt_of_le hu'
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  rw [neg_mul, h.mass_eq b a hg.smooth (fun t ht =>
    hg.vanishes t (le_trans (min_le_left _ _) ht)) hy' hx'] at h₂
  exact h₁.not_ge (neg_pos.mp h₂).le

omit [FiniteDimensional ℝ E] in
private theorem average_error {S : Set E} (h : RealPair e G) (hS : IsCompact S)
    (he : S ⊆ e.source) (hρ : Bump ρ δ) (z : E) {c ε : ℝ} {p : ℂ}
    (hp : 0 < c * mass μ e ρ S z)
    (hs : ∀ y ∈ S, dist (e y) z < δ → 0 ≤ c * jac e y ∧ ‖G y - p‖ ≤ ε) :
    ‖(c * mass μ e ρ S z)⁻¹ • (c • convolution μ e G ρ S z) - p‖ ≤ ε := by
  have hi : Integrable (weight e ρ z) (μ.restrict S) := h.weight_int hρ.smooth hS he _
  have hi' : Integrable (fun y => weight e ρ z y • G y) (μ.restrict S) :=
    h.convolution_int hρ.smooth hS he _
  apply le_of_mul_le_mul_left _ hp
  rw [← Real.norm_of_nonneg hp.le, ← norm_smul, smul_sub, Real.norm_of_nonneg hp.le,
    smul_inv_smul₀ hp.ne', mul_smul]
  unfold convolution mass
  rw [← smul_sub, ← integral_smul_const, ← integral_sub hi' (hi.smul_const p),
    ← integral_smul, ← integral_const_mul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.const_mul c).mul_const ε)
  filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
  rw [← smul_sub, ← mul_smul, norm_smul, Real.norm_eq_abs]
  by_cases hd : dist (e y) z < δ
  · obtain ⟨hsg,hy'⟩ := hs y hy hd
    have hn : 0 ≤ c * weight e ρ z y := by
      unfold weight
      rw [mul_left_comm]
      exact mul_nonneg (hρ.nonneg _) hsg
    rw [abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hy' hn
  rw [dist_comm,dist_eq_norm] at hd
  simp [weight,hρ.vanishes _ (le_of_not_gt hd)]

/-- Normalized signed convolutions approximate the continuous function
uniformly on an inner ball, including all critical values. -/
theorem approximate (b : Module.Basis (Fin (m+1)) ℝ E)
    (a : Window e o (2*r)) (h : RealPair e G) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F (ball o r) ∧
      ∀ z ∈ ball o r, dist (F z) (G (e.symm z)) ≤ ε := by
  let := FiniteDimensional.proper ℝ E
  have hr : 0 < r := by linarith [a.pos]
  have hsm : ball o r ⊆ ball o (2*r) := ball_subset_ball (by linarith)
  obtain ⟨c,hc,x,hx,hx',hpos⟩ := h.orientation b a
  have hcont : ContinuousOn (G ∘ e.symm) (closedBall o (3 * (2*r))) :=
    ContinuousOn.comp (t:=e.source)
      (fun y hy => (h.smooth y hy).continuousAt.continuousWithinAt)
      (e.symm.continuousOn.mono a.sub) (fun y hy => e.map_target (a.sub hy))
  obtain ⟨η,hη,hun⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hcont) ε hε
  obtain ⟨τ,hτ,hxτ⟩ := h.local_sign hx hpos
  let δ := min r (min η τ)
  obtain ⟨g,hg⟩ := exists_bump E (show 0 < δ from lt_min hr (lt_min hη hτ))
  let ν : Measure E := Measure.addHaar
  have hs (t : E) (ht : 2*r ≤ ‖t‖) : g t = 0 :=
    hg.vanishes t (le_trans (min_le_left _ _) (by linarith))
  have hm := h.mass_pos (μ:=ν) a hg hx hx' hpos
    (fun u hu hu' => hxτ u (a.source hu) (lt_of_lt_of_le hu'
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  refine ⟨fun z => (c * mass ν e g (region e o (2*r)) (e x))⁻¹ •
    (c • convolution ν e G g (region e o (2*r)) z), ?_, ?_⟩
  · intro z hz
    exact ((h.convolution_holomorphic (μ:=ν) b a hg.smooth hs (hsm hz)).const_smul
      c).const_smul (c * mass ν e g (region e o (2*r)) (e x))⁻¹ |>.differentiableWithinAt
  intro z hz
  rw [dist_eq_norm]
  rw [h.mass_eq b a hg.smooth hs hx' (hsm hz)] at hm ⊢
  apply h.average_error a.compact a.source hg z hm
  intro y hy hd
  have hd₁ : dist (e y) z < r := lt_of_lt_of_le hd (min_le_left _ _)
  have hd₂ : dist (e y) z < η := lt_of_lt_of_le hd
    (le_trans (min_le_right _ _) (min_le_left _ _))
  refine ⟨hc y (a.source hy) (mem_ball.mpr (by
    linarith [dist_triangle (e y) z o, mem_ball.mp hz])), ?_⟩
  have ht := hun (e y) (a.image hy) z
    (mem_closedBall.mpr (by linarith [mem_ball.mp hz])) hd₂
  simpa only [Function.comp_apply,e.left_inv (a.source hy),dist_eq_norm] using ht.le

end RealPair
end KahlerRigidity.AtlasInverse
