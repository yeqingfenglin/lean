import KahlerRigidity.CurveUniformizationNormalization

/-!
# Harnack propagation for normalized Green functions

The normalizations are bounded at a single point. A local Harnack
inequality on half disks propagates the bound to every compact set.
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

omit [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X] in
theorem large_inside (P : LogPole f p) {S : Set X} (hS : IsCompact S) :
    ∀ᶠ R : ℝ in atTop, P.s < R ∧ S ⊆ inside f R := by
  obtain ⟨A,hA⟩ := hS.bddAbove_image P.hol.continuous.norm.continuousOn
  filter_upwards [eventually_gt_atTop P.s,eventually_gt_atTop A] with R hR hR'
  exact ⟨hR,fun z hz => lt_of_le_of_lt (hA (mem_image_of_mem _ hz)) hR'⟩

omit [ConnectedSpace X] [NoncompactSpace X] in
theorem local_estimates (P : LogPole f p) (x : X) (c : Centered x) :
    ∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ c.e.target ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ c.e.symm '' closedBall 0 r, |P.weight x y| ≤ A ∧
      HarmonicGerm (P.weight x - P.weight y) y := by
  obtain ⟨r,hr,ht,hw⟩ := c.small_disk (P.compatible univ x (mem_univ x))
  obtain ⟨A,hA⟩ := (c.compact_disk ht).exists_bound_of_continuousOn
    (show ContinuousOn (P.weight x) _ from fun y hy => (hw hy).1.continuousWithinAt)
  refine ⟨r,hr,ht,max A 0,le_max_right _ _,fun y hy => ⟨?_,(hw hy).2⟩⟩
  exact (Real.norm_eq_abs _ ▸ hA y hy : |P.weight x y| ≤ A).trans (le_max_left _ _)

theorem compare_near (x : X) : ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ᶠ R in atTop,
    ∀ y ∈ U, ∀ z ∈ U, N.v R y ≤ 9 * N.v R z + C := by
  let c := centered x
  obtain ⟨r,hr,ht,A,hA,hw⟩ := local_estimates P x c
  have hs : closedBall (0:ℂ) (r/2) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall (half_le_self hr.le)
  refine ⟨_,c.disk_nhds (half_pos hr) (hs.trans ht),18*A,?_⟩
  filter_upwards [large_inside P (c.compact_disk ht)] with R hR
  let g := (N.v R + P.weight x) + (fun _ => A)
  have hh := c.chart_harmonic ht (show ∀ y ∈ c.e.symm '' closedBall 0 r, HarmonicGerm g y
    from fun y hy => (N.harmonic_near hR.1 (hR.2 hy) (hw y hy).2).add (HarmonicGerm.const A))
  have hpos : ∀ t ∈ closedBall (0:ℂ) r, 0 ≤ (g ∘ c.e.symm) t := by
    intro t ht
    have hy := mem_image_of_mem c.e.symm ht
    change 0 ≤ N.v R _ + P.weight x _ + A
    linarith [(abs_le.mp (hw _ hy).1).1,N.nonneg hR.1 (subset (hR.2 hy))]
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  have h₁ := Disk.harnack_half hr hh hpos (ball_subset_closedBall hy)
  have h₂ := harnack_center hr hh hpos (ball_subset_closedBall hz)
  simp only [Function.comp_apply,g,Pi.add_apply] at h₁ h₂
  linarith only [h₁,h₂,(abs_le.mp (hw _ (mem_image_of_mem _ (hs (ball_subset_closedBall hy)))).1).1,
    (abs_le.mp (hw _ (mem_image_of_mem _ (hs (ball_subset_closedBall hz)))).1).2]

theorem bounded_point (x : X) : ∃ A : ℝ, ∀ᶠ R in atTop, N.v R x ≤ A := by
  let S := {x | ∃ A : ℝ, ∀ᶠ R in atTop, N.v R x ≤ A}
  have hloc (x : X) : ∀ᶠ y in 𝓝 x, x ∈ S ↔ y ∈ S := by
    obtain ⟨U,hU,C,h⟩ := N.compare_near x
    have ht (y : X) (hy : y ∈ U) (z : X) (hz : z ∈ U) (hs : y ∈ S) : z ∈ S := by
      obtain ⟨A,hA⟩ := hs
      refine ⟨9*A+C,?_⟩
      filter_upwards [h,hA] with R hR hR'
      linarith [hR z hz y hy]
    filter_upwards [hU] with y hy
    exact ⟨ht x (mem_of_mem_nhds hU) y hy,ht y hy x (mem_of_mem_nhds hU)⟩
  have hcl : IsClopen S := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro z hz
      filter_upwards [hloc z] with y hy
      exact fun h => hz (hy.mpr h)
    · refine isOpen_iff_mem_nhds.mpr ?_
      intro z hz
      filter_upwards [hloc z] with y hy
      exact hy.mp hz
  have hp : p ∈ S := ⟨3*N.C,(eventually_gt_atTop P.s).mono (fun R hR => (N.bounds R hR).2.2.1)⟩
  change x ∈ S
  rw [hcl.eq_univ ⟨p,hp⟩]
  exact mem_univ x

theorem bounded_compact {S : Set X} (hS : IsCompact S) :
    ∃ A : ℝ, ∀ᶠ R in atTop, ∀ y ∈ S, N.v R y ≤ A := by
  apply hS.induction_on (p:=fun t => ∃ A : ℝ, ∀ᶠ R in atTop, ∀ y ∈ t, N.v R y ≤ A)
  · exact ⟨0,Eventually.of_forall (by simp)⟩
  · intro s t h hs
    obtain ⟨A,hA⟩ := hs
    exact ⟨A,hA.mono fun _ hu y hy => hu y (h hy)⟩
  · intro s t hs ht
    obtain ⟨A,hA⟩ := hs
    obtain ⟨B,hB⟩ := ht
    refine ⟨max A B,?_⟩
    filter_upwards [hA,hB] with R ha hb
    exact fun y hy => hy.elim (fun h => (ha y h).trans (le_max_left _ _))
      (fun h => (hb y h).trans (le_max_right _ _))
  · intro x _
    obtain ⟨A,hA⟩ := N.bounded_point x
    obtain ⟨U,hU,C,hC⟩ := N.compare_near x
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,9*A+C,?_⟩
    filter_upwards [hA,hC] with R ha hc
    intro y hy
    linarith [hc y hy x (mem_of_mem_nhds hU)]

theorem oscillation_near (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ᶠ R in atTop, ∀ y ∈ U, |N.v R y - N.v R x| ≤ ε := by
  let c := centered x
  obtain ⟨r,hr,ht,A,hA,hw⟩ := local_estimates P x c
  obtain ⟨M,hM⟩ := N.bounded_compact (c.compact_disk ht)
  let b := fun z : ℂ => 2 * ‖z‖ / (r - ‖z‖) * (2*(M+A))
  have hb : ContinuousAt b 0 := by
    have hn : ContinuousAt (fun z : ℂ => ‖z‖) 0 := continuous_norm.continuousAt
    exact (((continuousAt_const.mul hn).div (continuousAt_const.sub hn)
      (by simpa using hr.ne'))).mul continuousAt_const
  have hb' : b 0 < ε/2 := by simpa [b] using half_pos hε
  have hw' := (P.compatible univ x (mem_univ _)).self_of_nhds.1
  have hc : ContinuousAt (fun z => |P.weight x z - P.weight x x|) x :=
    (hw'.sub continuousAt_const).abs
  have hc' : |P.weight x x - P.weight x x| < ε/2 := by simpa using half_pos hε
  have he : ∀ᶠ z in 𝓝 x,
      z ∈ c.e.source ∧ c.e z ∈ ball (0:ℂ) r ∧ b (c.e z) < ε/2 ∧
        |P.weight x z - P.weight x x| < ε/2 := by
    have h₀ : Tendsto c.e (𝓝 x) (𝓝 0) := c.zero ▸ c.e.continuousAt c.src
    exact (c.e.open_source.eventually_mem c.src).and ((h₀.eventually
      (ball_mem_nhds 0 hr)).and ((h₀.eventually (hb.eventually (gt_mem_nhds hb'))).and
        (hc.eventually (gt_mem_nhds hc'))))
  refine ⟨_,he,?_⟩
  filter_upwards [large_inside P (c.compact_disk ht),hM] with R hR hM'
  have hh := c.chart_harmonic ht (fun y hy =>
    N.harmonic_near hR.1 (hR.2 hy) (hw y hy).2)
  have hbd : ∀ z ∈ closedBall (0:ℂ) r, |((N.v R + P.weight x) ∘ c.e.symm) z| ≤ M + A := by
    intro z hz
    have hy := mem_image_of_mem c.e.symm hz
    refine (abs_add_le _ _).trans (add_le_add ?_ (hw _ hy).1)
    rw [abs_of_nonneg (N.nonneg hR.1 (subset (hR.2 hy)))]
    exact hM' _ hy
  rintro y ⟨hy,hz,hb'',hc''⟩
  have h := (Disk.oscillation hh hbd hz).trans hb''.le
  simp only [Function.comp_apply,Pi.add_apply,c.e.left_inv hy,c.symm_zero] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hc''
  exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

end LogPole.Normalization

end KahlerRigidity.Liu.Curve
