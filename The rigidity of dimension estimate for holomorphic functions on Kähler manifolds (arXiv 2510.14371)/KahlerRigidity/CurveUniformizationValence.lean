import KahlerRigidity.CurveUniformizationSupport

/-!
# Finite valence on complete nonnegatively curved complex curves

The maximum principle for a sum of shifted distance barriers counts distinct
zeros of a polynomial growth function without using a global coordinate.
Applying the count after translation bounds every fiber by the growth order.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set PoincareMT Metric Real
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.Curve

variable {X ι : Type*} [MetricSpace X] [Fintype ι] [Nonempty ι]
    {f : X → ℂ} {p : ι → X} {q x : X} {b : ℝ}

/-- Logarithmic quotient, used only off the zero set. -/
def potential (f : X → ℂ) (p : ι → X) (b ε : ℝ) (x : X) :=
  log (‖f x‖^2) + (-2*b) * ∑ i, log (dist (p i) x - ε)

omit [Nonempty ι] in
theorem potential_continuousAt (hf : Continuous f) (hn : f x ≠ 0) {ε : ℝ}
    (hd : ∀ i, ε < dist (p i) x) : ContinuousAt (potential f p b ε) x := by
  refine ((hf.continuousAt.norm.pow 2).log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).add (continuousAt_const.mul ?_)
  exact tendsto_finsetSum _ (fun i _ => ((continuousAt_const.dist continuousAt_id).sub
    continuousAt_const).log (sub_pos.mpr (hd i)).ne')

/-- The potential tends to minus infinity near each zero. The exponent
of each logarithmic pole is strictly smaller than one. -/
theorem near_zero (hf : Continuous f) (hx : f x = 0) (hi : Function.Injective p)
    (hlocal : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ L * dist x y)
    (hb : 0 < b) (hb' : b < 1) (A : ℝ) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 → potential f p b 0 y < A := by
  classical
  obtain ⟨i,hi',M,hM,hl⟩ : ∃ i, (∀ j, j ≠ i → p j ≠ x) ∧ ∃ M : ℝ,
      0 < M ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M * dist (p i) y := by
    by_cases h : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨L,hL,hl⟩ := hlocal
      refine ⟨i,fun j hj => hi.ne hj,L+1,by positivity,?_⟩
      filter_upwards [hl] with y hy
      exact hy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) dist_nonneg)
    · push Not at h
      let i := Classical.arbitrary ι
      refine ⟨i,fun j _ => h j,1,one_pos,?_⟩
      have he : ‖f x‖ < dist (p i) x := by rw [hx,norm_zero]; exact dist_pos.mpr (h i)
      simpa using (hf.norm.continuousAt.eventually_lt
        (continuousAt_const.dist continuousAt_id) he).mono (fun _ ht => ht.le)
  let B := fun y => ∑ j ∈ Finset.univ.erase i, log (dist (p j) y)
  have hB : ContinuousAt B x :=
    tendsto_finsetSum _ (fun j hj => (continuousAt_const.dist continuousAt_id).log
      (dist_ne_zero.mpr (hi' j (Finset.mem_erase.mp hj).1)))
  let t := (A + 2*b*(B x - 1 - log M)) / (2*(1-b))
  have hs : ‖f x‖ < exp t := by rw [hx,norm_zero]; exact exp_pos _
  filter_upwards [hl, hB.eventually (lt_mem_nhds (sub_one_lt (B x))),
    hf.norm.continuousAt.eventually (gt_mem_nhds hs)] with y hy hyB hyf hn
  have hn' := norm_pos_iff.mpr hn
  have hd : 0 < dist (p i) y := pos_of_mul_pos_right (hn'.trans_le hy) hM.le
  have hm := log_le_log hn' hy
  rw [log_mul hM.ne' hd.ne'] at hm
  have hn'' := (log_lt_iff_lt_exp hn').mpr hyf
  have ht := (lt_div_iff₀ (by linarith : 0 < 2*(1-b))).mp hn''
  simp only [potential, sub_zero, log_pow, Nat.cast_ofNat]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  change 2 * log ‖f y‖ + -2*b * (log (dist (p i) y) + B y) < A
  linarith only [ht, mul_le_mul_of_nonneg_left hm hb.le,
    mul_lt_mul_of_pos_left (show B x - 1 < B y from hyB) hb]

omit [Nonempty ι] in
/-- At infinity the combined weight exceeds the polynomial order. -/
theorem near_infinity [ProperSpace X] {d : ℕ}
    (hg : HasGrowth q d f) (p : ι → X)
    (hb : 0 < b) (hbd : (d:ℝ) < b * Fintype.card ι) (A : ℝ) :
    ∀ᶠ y in cocompact X, f y ≠ 0 → potential f p b 0 y < A := by
  obtain ⟨M,hM,hf⟩ := hg
  let r (y : X) := 1 + dist q y
  have hr : Tendsto r (cocompact X) atTop :=
    tendsto_atTop_mono (fun y => le_add_of_nonneg_left zero_le_one)
      (tendsto_dist_left_cocompact_atTop q)
  have hev : ∀ᶠ y in cocompact X, ∀ i, r y / 2 ≤ dist (p i) y := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(tendsto_dist_left_cocompact_atTop q).eventually
      (eventually_ge_atTop (2 * dist q (p i) + 1))] with y hy
    unfold r
    linarith [dist_triangle q (p i) y]
  let t := (2 * log (M+1) + 2*b * (Fintype.card ι) * log 2 - A) /
    (2*(b * Fintype.card ι - d))
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (exp t))] with y hdy hty hn
  have hp : 0 < r y := by unfold r; positivity
  have ht := (lt_log_iff_exp_lt hp).mpr hty
  have hl := (div_lt_iff₀ (by linarith : 0 < 2*(b * Fintype.card ι - d))).mp ht
  have h₁ := log_le_log (norm_pos_iff.mpr hn) ((hf y).trans
    (show M * r y ^ d ≤ (M+1) * r y ^ d from
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity)))
  rw [log_mul (by positivity) (by positivity), log_pow] at h₁
  have h₂ : ∑ _ : ι, log (r y / 2) ≤ ∑ i, log (dist (p i) y) :=
    Finset.sum_le_sum fun i _ => log_le_log (by positivity) (hdy i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, log_div hp.ne' (by norm_num)] at h₂
  simp only [potential, sub_zero, log_pow, Nat.cast_ofNat]
  linarith only [hl, h₁, mul_le_mul_of_nonneg_left h₂ hb.le]

omit [Fintype ι] [Nonempty ι] in
theorem positive_distances (hp : ∀ i, f (p i) = 0) (hn : f x ≠ 0) (i : ι) :
    0 < dist (p i) x :=
  dist_pos.mpr (fun h => hn (h ▸ hp i))

theorem compact_level [ProperSpace X] {d : ℕ} (hf : Continuous f) (hg : HasGrowth q d f)
    (hi : Function.Injective p) (hp : ∀ i, f (p i) = 0)
    (hlocal : ∀ x, f x = 0 → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ L * dist x y)
    (hb : 0 < b) (hb' : b < 1) (hbd : (d:ℝ) < b * Fintype.card ι) (A : ℝ) :
    IsCompact {y | f y ≠ 0 ∧ A ≤ potential f p b 0 y} := by
  let s := {y | f y ≠ 0 ∧ A ≤ potential f p b 0 y}
  have hclosed : IsClosed s := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro x hx
    by_cases hn : f x = 0
    · filter_upwards [near_zero hf hn hi (hlocal _ hn) hb hb' A] with y hy
      exact fun hy' => (hy hy'.1).not_ge hy'.2
    have ht : potential f p b 0 x < A := lt_of_not_ge fun h => hx ⟨hn,h⟩
    filter_upwards [(potential_continuousAt hf hn (positive_distances hp hn)).eventually
      (gt_mem_nhds ht)] with y hy
    exact fun hy' => hy.not_ge hy'.2
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (near_infinity hg p hb hbd A)
  refine hK.of_isClosed_subset hclosed ?_
  intro y hy
  by_contra hn
  exact (h hn hy.1).not_ge hy.2

omit [Nonempty ι] in
theorem shift_bounds (hb : 0 < b) {ε : ℝ} (he : 0 < ε)
    (hd : ∀ i, 2 * ε < dist (p i) x) :
    potential f p b 0 x ≤ potential f p b ε x ∧
    potential f p b ε x ≤ potential f p b 0 x + 2*b*Fintype.card ι*log 2 := by
  have hu : ∑ i, log (dist (p i) x - ε) ≤ ∑ i, log (dist (p i) x) := by
    refine Finset.sum_le_sum (fun i _ => log_le_log ?_ (sub_le_self _ he.le))
    linarith [hd i]
  have hl : ∑ i, (log (dist (p i) x) - log 2) ≤ ∑ i, log (dist (p i) x - ε) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← log_div (by linarith [hd i]) (by norm_num)]
    exact log_le_log (by linarith [hd i]) (by linarith [hd i])
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
  simp only [potential,sub_zero]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu hb.le,
    mul_le_mul_of_nonneg_left hl hb.le]

theorem exists_multipole_max [ProperSpace X] {d : ℕ} (hf : Continuous f) (hg : HasGrowth q d f)
    (hi : Function.Injective p) (hp : ∀ i, f (p i) = 0)
    (hlocal : ∀ x, f x = 0 → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ L * dist x y)
    (hb : 0 < b) (hb' : b < 1) (hbd : (d:ℝ) < b * Fintype.card ι)
    (hn : ∃ y, f y ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ x, f x ≠ 0 ∧ (∀ i, ε < dist (p i) x) ∧
      IsLocalMax (potential f p b ε) x := by
  obtain ⟨a,ha⟩ := hn
  let A := potential f p b 0 a - 2*b*Fintype.card ι*log 2 - 1
  let s := {y | f y ≠ 0 ∧ A ≤ potential f p b 0 y}
  have hs : IsCompact s := compact_level hf hg hi hp hlocal hb hb' hbd A
  have hma : a ∈ s := ⟨ha, sub_le_self _ one_pos.le |>.trans
    (sub_le_self _ (by have := log_pos (by norm_num : (1:ℝ)<2); positivity))⟩
  have hne : s.Nonempty := ⟨a,hma⟩
  have hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ y ∈ s, 2*ε < dist (p i) y := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hne
      (show ContinuousOn (dist (p i)) s from (continuous_const.dist continuous_id).continuousOn)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (half_pos (positive_distances hp hz.1 i)))] with ε he y hy
    exact (by linarith : 2*ε < dist (p i) z).trans_le (hmin hy)
  obtain ⟨ε,he,hl⟩ := (eventually_mem_nhdsWithin.and hall).exists
  change 0 < ε at he
  have hl' (y : X) (hy : y ∈ s) (i : ι) : ε < dist (p i) y := by linarith [hl i y hy]
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn hne (f:=potential f p b ε)
    (fun y hy => (potential_continuousAt hf hy.1 (hl' y hy)).continuousWithinAt)
  have hx' : A < potential f p b 0 x := by
    unfold A
    linarith only [((shift_bounds (f:=f) hb he (fun i => hl i a hma)).1.trans
      (hm hma)).trans (shift_bounds hb he (fun i => hl i x hx)).2]
  refine ⟨ε,he,x,hx.1, hl' x hx, hm.isLocalMax ?_⟩
  exact inter_mem (hf.continuousAt.eventually (eventually_ne_nhds hx.1))
    ((potential_continuousAt hf hx.1 (positive_distances hp hx.1)).eventually
      (le_mem_nhds hx'))

end KahlerRigidity.Liu.Curve

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q : X} {d : ℕ} {f : X → ℂ}

/-- Distinct zeros of a nontrivial polynomial growth function on a complete
nonnegatively curved Kähler curve cost at least one unit of growth each. -/
theorem curve_zero_count (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hn : ∃ x, f x ≠ 0)
    {ι : Type*} [Fintype ι] {p : ι → X} (hi : Function.Injective p) (hp : ∀ i, f (p i) = 0) :
    Fintype.card ι ≤ d := by
  by_contra! h
  let _ : ProperSpace X := proper_of_complete hc hd
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt h)
  have hpos : 0 < (Fintype.card ι : ℝ) := by positivity
  obtain ⟨b,hb₀,hb₁⟩ := exists_between ((div_lt_one hpos).mpr
    (show (d:ℝ) < Fintype.card ι by exact_mod_cast h))
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb₀
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha (show MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f
    from hf.1)
  have hlocal (x : X) (hx : f x = 0) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ L * dist x y := by
    simpa only [hx,dist_zero_right] using smooth_control hd x (hs x)
  obtain ⟨ε,he,x,hx,hδ,hm⟩ := Curve.exists_multipole_max hs.continuous
    (show HasGrowth q d f from hf.2) hi hp hlocal hb' hb₁ ((div_lt_iff₀ hpos).mp hb₀) hn
  exact K.no_multipole_max hc hd hb hs hl p x he hδ hb' hx hm

/-- Uniform finite valence, with no properness assumption on the map. -/
theorem curve_fiber_bound (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hn : ∃ x y, f x ≠ f y) (a : ℂ) :
    {x | f x = a}.Finite ∧ {x | f x = a}.ncard ≤ d := by
  have hs : (fun x => f x - a) ∈ O 1 q d := by
    refine (O 1 q d).sub_mem hf (show (fun _ => a) ∈ O 1 q d from
      mem_growthSpace.mpr ⟨mdifferentiable_const, ‖a‖, norm_nonneg _, fun x => ?_⟩)
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))
  have ht : ∃ x, f x - a ≠ 0 := by
    by_contra! h
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy ((sub_eq_zero.mp (h x)).trans (sub_eq_zero.mp (h y)).symm)
  have hcard (t : Set X) (ht' : t ⊆ {x | f x = a}) (hfin : t.Finite) : t.ncard ≤ d := by
    let _ := hfin.fintype
    rw [← Set.fintypeCard_eq_ncard]
    exact K.curve_zero_count ha hc hd hb hs ht (p:=fun x : t => x.val) Subtype.val_injective
      (fun x => sub_eq_zero.mpr (ht' x.property))
  have hfin : {x | f x = a}.Finite := by
    by_contra! h
    obtain ⟨t,ht',hfin,he⟩ := h.exists_subset_ncard_eq (d+1)
    exact (Nat.not_succ_le_self d) (he ▸ hcard t ht' hfin : d+1 ≤ d)
  exact ⟨hfin,hcard _ Subset.rfl hfin⟩

end KahlerRigidity.Liu.ParallelComplexStructure
