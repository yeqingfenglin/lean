import KahlerRigidity.CurveUniformizationHarnack

/-!
# A limiting potential

Take limits of the normalized Green functions along a single ultrafilter.
Local oscillation estimates give uniform approximation on compact sets.
In each chart the limit is harmonic after the local correction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter Set Metric InnerProductSpace
open scoped Manifold Topology

namespace KahlerRigidity.Liu.Curve

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] {x : X}
    {p : X} {f : X → ℂ} {R : ℝ}

namespace LogPole.Normalization

variable [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X]
    {P : LogPole f p} (N : P.Normalization)

abbrev levels : Filter ℝ := ↑(Ultrafilter.of (atTop : Filter ℝ))

theorem levels_le : levels ≤ (atTop : Filter ℝ) := Ultrafilter.of_le _

theorem limit_of_bounds {a b : ℝ} {g : ℝ → ℝ}
    (h : ∀ᶠ R in atTop, g R ∈ Icc a b) :
    ∃ c ∈ Icc a b, Tendsto g levels (𝓝 c) := by
  obtain ⟨c,hc,hc'⟩ := (isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds'
    (Ultrafilter.map g (Ultrafilter.of atTop))
    (Ultrafilter.mem_map.mpr (Ultrafilter.mem_coe.mp (h.filter_mono levels_le)))
  rw [Ultrafilter.coe_map] at hc'
  exact ⟨c,hc,hc'⟩

theorem limit_point (x : X) : ∃ c, Tendsto (fun R => N.v R x) levels (𝓝 c) := by
  obtain ⟨A,hA⟩ := N.bounded_point x
  have h : ∀ᶠ R in atTop, N.v R x ∈ Icc 0 A := by
    filter_upwards [hA,eventually_gt_atTop P.s,eventually_ge_atTop ‖f x‖] with R ha hr hx
    exact ⟨N.nonneg hr hx,ha⟩
  obtain ⟨c,_,hc⟩ := limit_of_bounds h
  exact ⟨c,hc⟩

theorem uniform_limit {w : X → ℝ}
    (hw : ∀ x, Tendsto (fun R => N.v R x) levels (𝓝 (w x)))
    {S : Set X} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in levels, ∀ y ∈ S, |w y - N.v R y| ≤ ε := by
  apply hS.induction_on (p:=fun t => ∀ᶠ R in levels, ∀ y ∈ t, |w y - N.v R y| ≤ ε)
  · exact Eventually.of_forall (by simp)
  · intro s t h hs
    exact hs.mono fun _ hu y hy => hu y (h hy)
  · intro s t hs ht
    filter_upwards [hs,ht] with R ha hb
    exact fun y hy => hy.elim (ha y) (hb y)
  intro x _
  obtain ⟨U,hU,h⟩ := N.oscillation_near x (show 0 < ε/3 by positivity)
  have he (y : X) (hy : y ∈ U) : |w y - w x| ≤ ε/3 :=
    le_of_tendsto ((hw y).sub (hw x)).abs ((h.mono fun _ hR => hR y hy).filter_mono levels_le)
  refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,?_⟩
  filter_upwards [h.filter_mono levels_le,(hw x).eventually
    (ball_mem_nhds (w x) (show 0 < ε/3 by positivity))] with R hR hx
  intro y hy
  have h' := mem_ball.mp hx
  rw [Real.dist_eq] at h'
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h'
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he y hy)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hR y hy)
  exact abs_le.mpr ⟨by linarith only [h₂,h₃,h₆],by linarith only [h₁,h₄,h₅]⟩

theorem harmonic_limit {w : X → ℝ}
    (hw : ∀ x, Tendsto (fun R => N.v R x) levels (𝓝 (w x))) (x : X) :
    HarmonicGerm (w + P.weight x) x := by
  let c := centered x
  obtain ⟨r,hr,ht,_,_,hl⟩ := local_estimates P x c
  apply c.of_center
  apply Disk.harmonic_of_approx (R:=r) _ 0 (mem_ball_self hr)
  intro ε hε
  obtain ⟨R,hR,hb⟩ := (((large_inside P (c.compact_disk ht)).filter_mono levels_le).and
    (N.uniform_limit hw (c.compact_disk ht) hε)).exists
  refine ⟨_,c.chart_harmonic ht (fun y hy =>
    N.harmonic_near hR.1 (hR.2 hy) (hl y hy).2),?_⟩
  intro z hz
  simp only [Function.comp_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  exact hb _ (mem_image_of_mem _ hz)

/-- Estimate the normalized regular part by a fixed logarithm. On
the inner sublevel the Harnack bound suffices. On the outer level the
normalizing constants give the bound directly. -/
theorem logarithmic_bound (N : P.Normalization) :
    ∃ C : ℝ, ∀ᶠ R in atTop, ∀ x ∈ sublevel f R, N.v R x ≤
      Real.log (max ‖f x‖ P.s) + C := by
  obtain ⟨A,hA⟩ := N.bounded_compact (P.compact P.s)
  let C := max A N.C - Real.log P.s
  let b := fun z => Real.log (max ‖f z‖ P.s)
  have hb : Continuous b := (P.hol.continuous.norm.sup continuous_const).log
    fun z => (P.pos.trans_le (le_max_right ‖f z‖ P.s)).ne'
  refine ⟨C,?_⟩
  filter_upwards [hA,eventually_gt_atTop P.s] with R ha hR
  intro x hx
  suffices N.v R x - b x ≤ C by linarith only [this,show b x = Real.log (max ‖f x‖ P.s) from rfl]
  refine lower_le_on_compact (P.compact R) ((N.continuous hR).sub hb.continuousOn) ?_ hx
  intro z hz hlt
  change max A N.C - Real.log P.s < N.v R z - b z at hlt
  have ht : P.s < ‖f z‖ := by
    by_contra! h
    rw [show b z = Real.log P.s from by simp [b,max_eq_right h]] at hlt
    linarith [ha z h,le_max_left A N.C]
  rw [show b z = Real.log ‖f z‖ by simp [b,max_eq_left ht.le]] at hlt
  have hzi : z ∈ inside f R := by
    rcases (show ‖f z‖ ≤ R from hz).eq_or_lt with he|he
    · rw [v,P.green_boundary hR he,he] at hlt
      linarith [(N.bounds R hR).2.1,le_max_right A N.C]
    exact he
  have he : z ≠ p := by
    intro he
    rw [he,P.zero,norm_zero] at ht
    exact ht.not_ge P.pos.le
  refine ⟨mem_of_superset ((P.opened R).mem_nhds hzi) subset,?_⟩
  have hg := ((P.green_outside hR hzi he).sub (HarmonicGerm.const (N.m R))).sub
    (harmonic_log_norm P.hol (norm_pos_iff.mp (P.pos.trans ht)))
  refine hg.lower.congr ?_
  filter_upwards [(isOpen_lt continuous_const P.hol.continuous.norm).mem_nhds ht] with y hy
  simp [b,v,max_eq_left (show P.s ≤ ‖f y‖ from le_of_lt hy),P.outer y (le_of_lt hy)]

end LogPole.Normalization

theorem LogPole.potential [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X]
    (P : LogPole f p) : ∃ w : X → ℝ, (∀ x, HarmonicGerm (w + P.weight x) x) ∧
      ∃ C : ℝ, ∀ x, w x ≤ Real.log (max ‖f x‖ P.s) + C := by
  obtain ⟨N⟩ := P.normalization_exists
  choose w hw using N.limit_point
  obtain ⟨C,hC⟩ := N.logarithmic_bound
  refine ⟨w,N.harmonic_limit hw,C,fun x => le_of_tendsto (hw x) ?_⟩
  apply Eventually.filter_mono LogPole.Normalization.levels_le
  filter_upwards [hC,eventually_ge_atTop ‖f x‖] with R hc hx
  exact hc x hx

end KahlerRigidity.Liu.Curve
