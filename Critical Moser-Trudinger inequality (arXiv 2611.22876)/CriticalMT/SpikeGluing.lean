import CriticalMT.InteriorSpike
import CriticalMT.Paper
import KEBall.BedfordTaylorSmoothMax
import KEBall.BedfordTaylorCompactDifference

/-!
# Inserting a radial test into a fixed domain

Fix one nonzero smooth zero-boundary PSH function. A multiple of it is
strictly negative on a closed interior ball. On a collar we take the
smooth maximum of that multiple and a shifted logarithmic profile.
The full mass is fixed, while the possibly unbounded part of the energy
uses only the much smaller mass on the inner ball.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Topology
open KEBall KEBall.Cegrell KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn isSmoothPshOn_of_psh smoothDensity)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {Ω W : Opens (ComplexModel n)} {R r b : ℝ} {a : ComplexModel n}

open PshLines (PlurisubharmonicOn)

variable {ψ : ComplexModel n → ℝ}

/-- A single smooth competitor suffices. No solvability theorem is required. -/
structure TestDomain (Ω : Opens (ComplexModel n)) (ψ : ComplexModel n → ℝ)
    (W : Opens (ComplexModel n)) : Prop where
  neighborhood : closure (Ω : Set (ComplexModel n)) ⊆ W
  smooth : ContDiffOn ℝ ∞ ψ W
  psh : PlurisubharmonicOn (fun z => (ψ z : EReal)) Ω
  boundary : EqOn ψ 0 (frontier (Ω : Set (ComplexModel n)))
  nonzero : ∃ z ∈ Ω, ψ z ≠ 0

theorem TestDomain.mem (h : TestDomain Ω ψ W) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) :
    IsE0 Ω ψ := smooth_memE0 hΩ h.neighborhood h.smooth h.psh h.boundary

theorem TestDomain.scale (h : TestDomain Ω ψ W) {c : ℝ} (hc : 0 < c) :
    TestDomain Ω (fun z => c * ψ z) W := by
  have hs := isSmoothPshOn_of_psh (h.smooth.mono (subset_closure.trans h.neighborhood)) h.psh
  obtain ⟨z,hz,hne⟩ := h.nonzero
  exact ⟨h.neighborhood, contDiffOn_const.mul h.smooth,
    (isLocallyBoundedPshOn_of_isSmoothPshOn (smoothPsh_const_mul hs hc)).1,
    fun x hx => by simp only [h.boundary hx, Pi.zero_apply, mul_zero],
    z, hz, mul_ne_zero hc.ne' hne⟩

/-- Fix the radius, shift and boundary barrier before choosing the height. -/
theorem TestDomain.collar (h : TestDomain Ω ψ W) (hn : 0 < n)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) :
    ∃ (a : ComplexModel n) (r K : ℝ) (v : ComplexModel n → ℝ), 0 < r ∧ 2 ≤ K ∧
      TestDomain Ω v W ∧ closedBall a (2*r) ⊆ (Ω : Set (ComplexModel n)) ∧
      (∀ x ∈ closedBall a (2*r), v x ≤ -K-1) ∧
      (∀ b > 0, ∀ x ∈ closure (Ω : Set (ComplexModel n)), spike a r b x - K ≤ -2) := by
  obtain ⟨a, ha, hne⟩ := h.nonzero
  have hna := (nonpositive_bounded hn hΩ (h.mem hΩ) a ha).lt_of_ne hne
  have hc := (h.smooth.contDiffAt (W.isOpen.mem_nhds (h.neighborhood (subset_closure ha)))).continuousAt
  have hsmall : ∀ᶠ x in 𝓝 a, x ∈ Ω ∧ ψ x < ψ a / 2 :=
    Filter.Eventually.and (Ω.isOpen.mem_nhds ha : ∀ᶠ x in 𝓝 a, x ∈ Ω)
      (hc.tendsto.eventually_lt_const (by linarith))
  obtain ⟨s, hs, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hsmall
  let r := s / 2
  have hr : 0 < r := by unfold r; positivity
  have hr2 : 2*r = s := by unfold r; ring
  have hcl : IsCompact (closure (Ω : Set (ComplexModel n))) :=
    (isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset isClosed_closure
      (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨D,hD⟩ := (hcl.image (show Continuous (fun x => ‖r⁻¹ • (-a + x)‖ ^ 2) by fun_prop)).bddAbove
  let K := ((n:ℝ)+1) * Real.log (max 1 D) + 2
  have hk : 2 ≤ K := le_add_of_nonneg_left
    (mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _)))
  let c := (K+1) / (-(ψ a / 2))
  have hcp : 0 < c := div_pos (by linarith) (by linarith)
  refine ⟨a,r,K,_,hr,hk,h.scale hcp,fun x hx => (hball (hr2 ▸ hx)).1,?_,?_⟩
  · intro x hx
    rw [hr2] at hx
    have ht := mul_le_mul_of_nonneg_left (hball hx).2.le hcp.le
    refine ht.trans (le_of_eq ?_)
    dsimp [c]
    field_simp [hna.ne]
    ring
  · intro b hb x hx
    have hxD : ‖r⁻¹ • (-a+x)‖^2 ≤ max 1 D := (hD ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    have hm : (1 + b * ‖r⁻¹ • (-a+x)‖^2)/(1+b) ≤ max 1 D := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [le_max_left (1:ℝ) D]
    rw [spike_apply]
    unfold K
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hm)
      (by positivity : 0 ≤ (n:ℝ)+1)]

private theorem spike_nonneg (hr : 0 < r) (hb : 0 < b) {x : ComplexModel n}
    (hx : x ∉ ball a r) : 0 ≤ spike a r b x := by
  have h : r ≤ ‖-a + x‖ := by
    simpa only [mem_ball, not_lt, dist_eq_norm, sub_eq_neg_add] using hx
  have hi : 1 ≤ ‖r⁻¹ • (-a + x)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_le_inv_mul₀ hr]
    exact h
  rw [spike_apply]
  apply mul_nonneg (by positivity)
  apply Real.log_nonneg
  rw [one_le_div (by positivity)]
  exact add_le_add le_rfl (le_mul_of_one_le_right hb.le (one_le_pow₀ hi))

private theorem smoothMax_lower (x y : ℝ) : x-2 ≤ smoothMax x y := by
  by_cases h : y+1 ≤ x
  · rw [smoothMax_eq_left h]; linarith
  have h1 : y ≤ smoothMax x y := by
    have h2 := monotone_smoothMax_left y (min_le_right (y-1) x)
    change smoothMax (min (y-1) x) y ≤ smoothMax x y at h2
    rw [smoothMax_eq_right (by linarith [min_le_left (y-1) x])] at h2
    exact h2
  linarith

/-- The gluing is exact near the centre and near the outer boundary. -/
theorem insert_spike (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (h : TestDomain Ω ψ W) (hr : 0 < r) {K : ℝ} (hK : 2 ≤ K)
    (hball : closedBall a (2*r) ⊆ (Ω : Set (ComplexModel n)))
    (hlow : ∀ x ∈ closedBall a (2*r), ψ x ≤ -K-1)
    (hb : 0 < b) (hshift : ∀ x ∈ closure (Ω : Set (ComplexModel n)), spike a r b x - K ≤ -2) :
    ∃ (u : ComplexModel n → ℝ) (hu : TestDomain Ω u W),
      EqOn u (fun x => spike a r b x + -K) (ball a r) ∧
      (∀ x ∉ ball a r, -u x ≤ K+2) ∧
      topMeasure (hu.mem hΩ).locallyBoundedPsh univ =
        topMeasure (h.mem hΩ).locallyBoundedPsh univ := by
  classical
  let f (x) := spike a r b x + -K
  let g (x) := smoothMax (f x) (ψ x)
  let u (x) := if x ∈ ball a r then f x else g x
  have hf : ContDiff ℝ ∞ f := (spike_smooth hb a r).add contDiff_const
  have hg : ContDiffOn ℝ ∞ g W := contDiff_smoothMax.comp_contDiffOn (hf.contDiffOn.prodMk h.smooth)
  have hfP : IsSmoothPshOn Ω f := isSmoothPshOn_of_psh hf.contDiffOn
    (locallyBoundedPsh_add_const (isLocallyBoundedPshOn_of_isSmoothPshOn
      (spike_psh hb a r Ω)) (-K)).1
  have hgP : IsSmoothPshOn Ω g := isSmoothPshOn_smoothMax hfP
    (isSmoothPshOn_of_psh (h.smooth.mono (subset_closure.trans h.neighborhood)) h.psh)
  have hin : EqOn u f (ball a (2*r)) := by
    intro x hx
    by_cases hx' : x ∈ ball a r
    · exact if_pos hx'
    rw [show u x = g x from if_neg hx']
    apply smoothMax_eq_left
    unfold f
    linarith [hlow x (ball_subset_closedBall hx), spike_nonneg hr hb hx']
  have hout : EqOn u g (closedBall a r)ᶜ := fun _ hx => if_neg (fun hy => hx (ball_subset_closedBall hy))
  have hlocal (x : ComplexModel n) : u =ᶠ[𝓝 x] f ∨ u =ᶠ[𝓝 x] g := by
    by_cases hx : x ∈ closedBall a r
    · left
      filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith : r < 2*r) hx)] with y hy
      exact hin hy
    right
    filter_upwards [(isClosed_closedBall : IsClosed (closedBall a r)).isOpen_compl.mem_nhds hx] with y hy
    exact hout hy
  have hsm : ContDiffOn ℝ ∞ u W := by
    intro x hx
    rcases hlocal x with he | he
    · exact (hf.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
    exact ((hg.contDiffAt (W.isOpen.mem_nhds hx)).congr_of_eventuallyEq he).contDiffWithinAt
  have hpsh : PlurisubharmonicOn (fun z => (u z : EReal)) Ω := by
    intro x hx
    rcases hlocal x with he | he
    · apply ((isLocallyBoundedPshOn_of_isSmoothPshOn hfP).1 x hx).congr
      filter_upwards [he] with y hy
      rw [hy]
    apply ((isLocallyBoundedPshOn_of_isSmoothPshOn hgP).1 x hx).congr
    filter_upwards [he] with y hy
    rw [hy]
  have hcollar (x) (hx : x ∈ closure (Ω : Set (ComplexModel n))) (hψ : -1 ≤ ψ x) :
      u x = ψ x := by
    have hxr : x ∉ ball a r := fun hy => by
      linarith [hlow x (ball_subset_closedBall (ball_subset_ball (by linarith : r ≤ 2*r) hy))]
    rw [show u x = g x from if_neg hxr]
    exact smoothMax_eq_right (by unfold f; linarith [hshift x hx])
  have hz : EqOn u 0 (frontier (Ω : Set (ComplexModel n))) := by
    intro x hx
    have he : ψ x = 0 := h.boundary hx
    exact (hcollar x hx.1 (by linarith)).trans he
  have ha : a ∈ Ω := hball (mem_closedBall_self (by positivity))
  have hu : TestDomain Ω u W := ⟨h.neighborhood,hsm,hpsh,hz,a,ha,by
    rw [show u a = f a from if_pos (mem_ball_self hr)]
    unfold f
    linarith [hshift a (subset_closure ha)]⟩
  refine ⟨u,hu,fun x hx => if_pos hx,?_,?_⟩
  · intro x hx
    rw [show u x = g x from if_neg hx]
    unfold g f
    linarith [smoothMax_lower (spike a r b x + -K) (ψ x), spike_nonneg hr hb hx]
  · let S := closure {x ∈ Ω | ψ x ≤ -1}
    have hS : S ⊆ Ω := sublevel_closure_subset (h.mem hΩ) (by norm_num)
    have hSc : IsCompact S :=
      (isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset isClosed_closure
        (closure_minimal (fun _ hx => ball_subset_closedBall (hΩ hx.1)) isClosed_closedBall)
    apply topMeasure_total_eq_of_eq_off_compact _ _ hSc hS
    intro x hx
    exact hcollar x (subset_closure hx.1)
      (le_of_not_gt fun hy => hx.2 (subset_closure ⟨hx.1,hy.le⟩))

end CriticalMT
