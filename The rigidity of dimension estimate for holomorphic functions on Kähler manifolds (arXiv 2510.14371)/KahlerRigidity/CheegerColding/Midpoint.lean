import KahlerRigidity.CheegerColding.Segment

/-!
# Minimizing segments from approximate midpoints

Properness first gives exact midpoints. Repeated bisection then produces
step functions whose additive distance error halves at each step. A
cluster point in the product of compact balls gives a minimizing segment.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X]

private theorem exact_midpoint [ProperSpace X] (x y : X)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : X,
      dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε) :
    ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  let f := fun m => max (dist x m) (dist m y)
  have hc : Continuous f := by unfold f; fun_prop
  have hd := dist_nonneg (x := x) (y := y)
  obtain ⟨m, _, hmin⟩ := (isCompact_closedBall x (dist x y + 1)).exists_isMinOn
    ⟨x, mem_closedBall_self (by positivity)⟩ hc.continuousOn
  have hm : f m ≤ dist x y / 2 := by
    by_contra! hlt
    let ε := min 1 ((f m - dist x y / 2) / 2)
    have hε : 0 < ε := lt_min zero_lt_one (half_pos (sub_pos.mpr hlt))
    obtain ⟨z, hx, hy⟩ := h ε hε
    have hz : z ∈ closedBall x (dist x y + 1) := by
      rw [mem_closedBall, dist_comm]
      linarith only [hd, hx, show ε ≤ 1 from min_le_left ..]
    have hh : f m ≤ dist x y / 2 + ε := (hmin hz).trans (max_le hx hy)
    linarith only [hh, hlt, show ε ≤ (f m - dist x y / 2) / 2 from min_le_right ..]
  obtain ⟨hx,hy⟩ := max_le_iff.mp hm
  exact ⟨m, by linarith [dist_triangle x m y], by linarith [dist_triangle x m y]⟩

/-- The estimate from the left endpoint has no error. When two paths
are joined at the midpoint, only the first half contributes an error
to a distance across that midpoint. -/
private theorem dyadic_paths
    (h : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2)
    (n : ℕ) (x y : X) :
    ∃ u : ℝ → X, u 0 = x ∧ u 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      dist x (u t) ≤ t * dist x y ∧ ∀ s ∈ Icc (0 : ℝ) 1, s ≤ t →
        dist (u s) (u t) ≤ (t-s) * dist x y + (1/2 : ℝ)^n * dist x y := by
  induction n generalizing x y with
  | zero =>
    refine ⟨fun t => if t = 1 then y else x, by simp, by simp, fun t ht => ?_⟩
    dsimp only
    constructor
    · split
      · rename_i h1
        rw [h1, one_mul]
      · rw [dist_self]
        exact mul_nonneg ht.1 dist_nonneg
    · intro s _ hst
      rw [pow_zero, one_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hst) dist_nonneg))
      split <;> split <;> simp [dist_comm y x]
  | succ n ih =>
    obtain ⟨m, hm, hm'⟩ := h x y
    obtain ⟨u, hu₀, hu₁, hu⟩ := ih x m
    obtain ⟨v, hv₀, hv₁, hv⟩ := ih m y
    have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ≤ 1/2) :
        2*t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : ¬t ≤ 1/2) :
        2*t-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    refine ⟨fun t => if t ≤ 1/2 then u (2*t) else v (2*t-1),
      by norm_num [hu₀], by norm_num [hv₁], fun t ht => ?_⟩
    dsimp only
    by_cases ht' : t ≤ 1/2
    · rw [if_pos ht']
      obtain ⟨hb, hd⟩ := hu (2*t) (hl t ht ht')
      rw [hm] at hb hd
      refine ⟨by linarith only [hb], fun s hs hst => ?_⟩
      rw [if_pos (hst.trans ht'), pow_succ]
      linarith only [hd (2*s) (hl s hs (hst.trans ht')) (by linarith)]
    · rw [if_neg ht']
      obtain ⟨hb, hd⟩ := hv (2*t-1) (hr t ht ht')
      rw [hm'] at hb hd
      refine ⟨by linarith only [hm, hb, dist_triangle x m (v (2*t-1))], fun s hs hst => ?_⟩
      rw [pow_succ]
      by_cases hs' : s ≤ 1/2
      · rw [if_pos hs']
        have hcross := (hu 1 (right_mem_Icc.mpr zero_le_one)).2 (2*s)
          (hl s hs hs') (by linarith)
        rw [hu₁, hm] at hcross
        linarith only [hcross, hb, dist_triangle (u (2*s)) m (v (2*t-1))]
      · rw [if_neg hs']
        linarith only [hd (2*s-1) (hr s hs hs') (by linarith)]

/-- A proper metric space with arbitrarily accurate midpoints has
constant-speed minimizing segments joining every pair of points. -/
theorem segments_of_approximate_midpoints [ProperSpace X]
    (h : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ m : X,
      dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε) : HasSegments X := by
  intro x y
  have hm (a b : X) := exact_midpoint a b (h a b)
  choose u h₀ h₁ hu using fun i => dyadic_paths hm i x y
  let v := fun i t => if t ∈ Icc (0 : ℝ) 1 then u i t else x
  have hK := isCompact_univ_pi (fun _ : ℝ => isCompact_closedBall x (dist x y))
  obtain ⟨γ, _, hγ⟩ := hK.exists_mapClusterPt (f := atTop) (u := v) (by
    apply le_principal_iff.mpr
    change ∀ᶠ i : ℕ in atTop, ∀ t ∈ (Set.univ : Set ℝ), v i t ∈ closedBall x (dist x y)
    refine Eventually.of_forall fun i t _ => ?_
    unfold v
    split
    · rename_i ht
      rw [mem_closedBall, dist_comm]
      exact (hu i t ht).1.trans (mul_le_of_le_one_left dist_nonneg ht.2)
    · exact mem_closedBall_self dist_nonneg)
  obtain ⟨U, hU, htend⟩ := mapClusterPt_iff_ultrafilter.mp hγ
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun i => u i t) (U : Filter ℕ) (𝓝 (γ t)) := by
    simpa only [v, if_pos ht] using tendsto_pi_nhds.mp htend t
  have h0 : γ 0 = x := by
    have hh := hv 0 (left_mem_Icc.mpr zero_le_one)
    simp only [h₀] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have h1 : γ 1 = y := by
    have hh := hv 1 (right_mem_Icc.mpr zero_le_one)
    simp only [h₁] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hub (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) : dist (γ s) (γ t) ≤ (t-s) * dist x y := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have he := ((hpow.mono_left hU).mul_const (dist x y)).const_add ((t-s)*dist x y)
    rw [zero_mul, add_zero] at he
    exact le_of_tendsto_of_tendsto ((hv s hs).dist (hv t ht)) he
      (Eventually.of_forall fun i => (hu i t ht).2 s hs hst)
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) : dist (γ s) (γ t) = dist s t * dist x y := by
    rw [dist_comm s, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    refine le_antisymm (hub s hs t ht hst) ?_
    have hleft := hub 0 (left_mem_Icc.mpr zero_le_one) s hs hs.1
    have hright := hub t ht 1 (right_mem_Icc.mpr zero_le_one) ht.2
    rw [h0] at hleft
    rw [h1] at hright
    linarith only [hleft, hright, dist_triangle4 x (γ s) (γ t) y]
  refine ⟨γ, h0, h1, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hts
  · exact heq s hs t ht hst
  · rw [dist_comm, dist_comm s]
    exact heq t ht s hs hts

end KahlerRigidity.CheegerColding
