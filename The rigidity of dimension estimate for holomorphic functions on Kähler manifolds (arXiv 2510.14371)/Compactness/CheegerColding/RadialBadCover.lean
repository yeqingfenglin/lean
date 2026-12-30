import CheegerColding.RadialExtension

/-!
# A covering estimate for failure of radial extension

Contracting a slightly larger closed ball about the pole leaves mass
at most a constant times the scale. Small balls at bad points lie in
this complement. Contracting about their own centers gives a uniform
lower mass bound, even for a collapsed ambient measure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {n m : ℕ}

/-- Points on the indicated annulus with no segment extending by Lr
beyond any point at distance at most r from the given point. -/
def radialBadScale (p : Y) (a R L r : ℝ) : Set Y :=
  {x : Y | a ≤ dist p x ∧ dist p x ≤ R ∧
    ¬∃ y z : Y, dist x y ≤ r ∧ dist p y + dist y z = dist p z ∧ L*r ≤ dist y z}

section Mass

variable [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [μ.Regular]

omit [ProperSpace Y] [BorelSpace Y] [μ.Regular] in
private theorem radial_lower (h : CompactRadialComparison n 0 μ)
    (x : Y) {S : Set Y} (hS : IsCompact S) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t^n * μ.real S ≤ μ.real (radialImage x t S) := by
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall x
  have hsub : S ⊆ ball x (|R|+1) :=
    hR.trans (closedBall_subset_ball ((le_abs_self R).trans_lt (lt_add_one _)))
  have hm := h x (show 0 < |R|+1 by positivity) ht ht' hS hsub
  simp only [contractionFactor,zero_mul,Real.exp_zero,one_pow,one_mul] at hm
  exact (le_inv_mul_iff₀ (pow_pos ht n)).mp hm

omit [BorelSpace Y] in
/-- A uniform Euclidean power lower bound follows directly from compact
radial comparison, with no noncollapse assumption on the measure. -/
theorem CompactRadialComparison.uniform_ball_lower [μ.IsOpenPosMeasure]
    (h : CompactRadialComparison n 0 μ) (p : Y) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closedBall p R, ∀ r ∈ Ioo (0:ℝ) 1,
      c*r^n ≤ μ.real (ball x r) := by
  let S := closedBall p R
  let A := 4*(R+1)
  have hA : 0 < A := by unfold A; positivity
  have hc : IsCompact S := isCompact_closedBall _ _
  have hm : 0 < μ.real S := ENNReal.toReal_pos
    (ne_of_gt ((isOpen_ball.measure_pos μ (nonempty_ball.mpr hR)).trans_le
      (measure_mono ball_subset_closedBall))) hc.measure_lt_top.ne
  refine ⟨μ.real S / A^n,by positivity,?_⟩
  intro x hx r hr
  have h₀ : 0 < r := hr.1
  have h₁ : r ≤ A := by unfold A; linarith [hr.2]
  have ht : 0 < r/A := by positivity
  have hs : radialImage x (r/A) S ⊆ ball x r := by
    rintro y ⟨z,hz,_,hy⟩
    have hzx : dist z x < A := by
      unfold A
      linarith [dist_triangle z p x, mem_closedBall.mp hz, mem_closedBall.mp hx, dist_comm p x]
    exact mem_ball.mpr (hy.trans_lt ((mul_lt_mul_of_pos_left hzx ht).trans_eq
      (div_mul_cancel₀ _ hA.ne')))
  calc
    μ.real S / A^n * r^n = (r/A)^n * μ.real S := by rw [div_pow]; ring
    _ ≤ _ := radial_lower h x hc ht ((div_le_one hA).mpr h₁)
    _ ≤ _ := measureReal_mono hs measure_ball_lt_top.ne

private theorem radial_gap (h : CompactRadialComparison n 0 μ)
    (p : Y) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    let S := closedBall p R
    μ.real (S \ radialImage p t S) ≤ n*(1-t)*μ.real S := by
  intro S
  have hc : IsCompact S := isCompact_closedBall _ _
  have hs : radialImage p t S ⊆ S :=
    (radialImage_subset ht.le (Subset.refl (closedBall p R))).trans
      (closedBall_subset_closedBall (mul_le_of_le_one_left hR.le ht'))
  rw [measureReal_sdiff hs (compact_radialImage p ht.le hc).measurableSet hc.measure_lt_top.ne]
  have hb : 1 - n*(1-t) ≤ t^n := by
    have hb := one_add_mul_le_pow (show -2 ≤ t-1 by linarith) n
    rw [add_sub_cancel] at hb
    linarith
  have hvol := (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ μ.real S from measureReal_nonneg)).trans (radial_lower h p hc ht ht')
  linarith

omit [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem ball_subset_gap (p : Y) {a R L r : ℝ} (ha : 0 < a)
    (hL : 0 < L) (hr : 0 < r) (hr₁ : r < 1) (hr₂ : r < a/2)
    {x : Y} (hx : x ∈ radialBadScale p a R L r) :
    ball x r ⊆ closedBall p (R+1) \
      radialImage p (1-(2*L/a)*r) (closedBall p (R+1)) := by
  intro y hy
  have hxy : dist x y < r := by rw [dist_comm]; exact mem_ball.mp hy
  refine ⟨mem_closedBall.mpr (by
    linarith [dist_triangle p x y,dist_comm y p,hx.2.1]),?_⟩
  rintro ⟨z,_,hzy,hyp⟩
  have he : dist p y + dist y z = dist p z := by
    rw [dist_comm p y,dist_comm y z,dist_comm p z,hzy,hyp]
    ring
  apply hx.2.2
  refine ⟨y,z,hxy.le,he,?_⟩
  have hzp : a/2 ≤ dist z p := by
    linarith [hx.1,dist_triangle p y x,dist_comm x y,dist_comm p z,dist_nonneg (x:=y) (y:=z)]
  rw [dist_comm,hzy,sub_sub_cancel]
  calc
    L*r = (2*L/a)*r*(a/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hzp (by positivity)

theorem CompactRadialComparison.radial_bad_packing [μ.IsOpenPosMeasure]
    (h : CompactRadialComparison (m+1) 0 μ) (p : Y) {a R L : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ S : Finset Y,
      (∀ x ∈ S, x ∈ radialBadScale p a R L r) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r < dist x y) →
      (S.card:ℝ)*r^m ≤ C := by
  obtain ⟨c,hc,hc'⟩ := h.uniform_ball_lower p hR
  let U := closedBall p (R+1)
  let B := 2*L/a
  have hB : 0 < B := by unfold B; positivity
  have hU : 0 ≤ μ.real U := measureReal_nonneg
  refine ⟨((m+1:ℕ):ℝ)*B*μ.real U/c,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < min 1 (min (a/2) (1/B)) by positivity))] with r h₀ hsmall
  have hr : 0 < r := h₀
  obtain ⟨hr₁,hr₂,hr₃⟩ := (show r < 1 ∧ r < a/2 ∧ r < 1/B by
    simpa only [mem_Iio,lt_min_iff] using hsmall)
  let t := 1-B*r
  have ht : 0 < t := sub_pos.mpr ((lt_div_iff₀' hB).mp hr₃)
  have ht' : t ≤ 1 := sub_le_self _ (by positivity)
  intro S hs hsep
  have hd : PairwiseDisjoint (↑S : Set Y) (fun x => ball x r) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' => ?_
    linarith only [hsep x hx y hy hxy,dist_triangle x z y,dist_comm x z,
      mem_ball.mp hz,mem_ball.mp hz']
  have hsub : (⋃ x ∈ S, ball x r) ⊆ U \ radialImage p t U :=
    iUnion₂_subset fun x hx => ball_subset_gap p ha hL hr hr₁ hr₂ (hs x hx)
  have hf : μ U ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hm := measureReal_mono (μ := μ) hsub (measure_ne_top_of_subset sdiff_subset hf)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ne_top_of_subset ball_subset_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne)] at hm
  have hh : (S.card:ℝ)*(c*r^(m+1)) ≤ ((m+1:ℕ):ℝ)*(1-t)*μ.real U := calc
    _ = ∑ _x ∈ S, c*r^(m+1) := by simp
    _ ≤ ∑ x ∈ S, μ.real (ball x r) := by
      refine Finset.sum_le_sum fun x hx => hc' x (mem_closedBall.mpr ?_) r ⟨hr,hr₁⟩
      rw [dist_comm]
      exact (hs x hx).2.1
    _ ≤ _ := hm.trans (radial_gap h p (show 0 < R+1 by positivity) ht ht')
  rw [le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hr
  dsimp only [t] at hh
  rw [sub_sub_cancel,pow_succ] at hh
  linarith only [hh]

end Mass

/-- A finite cover at a given scale, with codimension-one counting
bound. The centers belong to the bad set even when it is not closed. -/
theorem CompactRadialComparison.radial_bad_cover
    [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [μ.Regular] [μ.IsOpenPosMeasure]
    (h : CompactRadialComparison (m+1) 0 μ) (p : Y) {a R L : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ S : Finset Y,
      (S.card:ℝ)*r^m ≤ C ∧ (∀ x ∈ S, x ∈ radialBadScale p a R L r) ∧
      ∀ x ∈ radialBadScale p a R L r, ∃ z ∈ S, dist x z ≤ 2*r := by
  classical
  obtain ⟨C,hC,hpack⟩ := h.radial_bad_packing p ha hR hL
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hpack] with r hr' hp
  have hr : 0 < r := hr'
  by_contra hno
  let A := radialBadScale p a R L r
  have hex (j : ℕ) : ∃ S : Finset Y, S.card = j ∧ (∀ x ∈ S, x ∈ A) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r < dist x y := by
    induction j with
    | zero => exact ⟨∅,by simp⟩
    | succ j ih =>
      obtain ⟨S,hS,hs,hsep⟩ := ih
      have hfail : ¬∀ x ∈ A, ∃ z ∈ S, dist x z ≤ 2*r :=
        fun hc => hno ⟨S,hp S hs hsep,hs,hc⟩
      push Not at hfail
      obtain ⟨x,hx,hfar⟩ := hfail
      have hn : x ∉ S := fun h' => by linarith [hfar x h',dist_self x]
      refine ⟨insert x S,by rw [Finset.card_insert_of_notMem hn,hS],?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        exact hs y hy
      intro y hy z hz hne
      rcases Finset.mem_insert.mp hy with rfl|hy'
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · exact (hne rfl).elim
        exact hfar _ hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · rw [dist_comm]
        exact hfar _ hy'
      exact hsep y hy' z hz hne
  obtain ⟨j,hj⟩ := exists_nat_gt (C/r^m)
  obtain ⟨S,hS,hs,hsep⟩ := hex j
  have hm := hp S hs hsep
  rw [hS] at hm
  exact hj.not_ge ((le_div_iff₀ (pow_pos hr m)).mpr hm)

end CheegerColding
