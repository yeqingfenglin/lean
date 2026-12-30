import KahlerRigidity.CurveUniformizationGreen

/-!
# Normalization at a logarithmic pole

Take the minimum of the singular Green function on the boundary of
a fixed small disk. Subtracting this minimum makes the regular part
nonnegative on the entire exhaustion. The two-sided Harnack estimate
controls its value at the pole by a constant independent of the level.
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

theorem harnack_center {g : ℂ → ℝ} {z : ℂ}
    (hr : 0 < R) (hu : HarmonicOnNhd g (closedBall 0 R))
    (hp : ∀ y ∈ closedBall (0:ℂ) R, 0 ≤ g y) (hz : z ∈ closedBall (0:ℂ) (R/2)) :
    g 0 ≤ 3 * g z := by
  have hx := mem_closedBall_zero_iff.mp hz
  have hlt : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have h := (Disk.harnack hu (fun y hy => hp y (sphere_subset_closedBall hy)) hlt).1
  have he : 1/3 ≤ (R - ‖z‖) / (R + ‖z‖) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right he (hp 0 (mem_closedBall_self hr.le))]

namespace LogPole

variable [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X]
    (P : LogPole f p)

theorem normalize (P : LogPole f p) :
    ∃ C : ℝ, ∀ R > P.s, ∃ m : ℝ, m ≤ 0 ∧ -m ≤ Real.log R - Real.log P.s + C ∧
      P.green R p - m ≤ 3 * C ∧ (∀ y ∈ sublevel f R, m ≤ P.green R y) := by
  let c := centered p
  obtain ⟨r,hr,ht,hc⟩ := c.small_disk (inter_mem P.local_eq
    (P.compatible univ p (mem_univ p)))
  let B := c.e.symm '' closedBall 0 r
  let D := c.e.symm '' closedBall 0 (r/2)
  let V := c.e.symm '' ball 0 (r/2)
  have hh : closedBall (0:ℂ) (r/2) ⊆ c.e.target :=
    (closedBall_subset_closedBall (half_le_self hr.le)).trans ht
  have hD : IsCompact D := c.compact_disk hh
  have ho : IsOpen V := c.open_disk hh
  have hp : p ∈ V := mem_of_mem_nhds (c.disk_nhds (half_pos hr) hh)
  have hVD : V ⊆ D := image_mono ball_subset_closedBall
  have hDB : D ⊆ B := image_mono (closedBall_subset_closedBall (half_le_self hr.le))
  have hn (z : X) (hz : z ∉ V) : z ≠ p := fun h => hz (h.symm ▸ hp)
  have hcont : ContinuousOn (-P.l) (D \ V) :=
    fun z hz => (P.cont z (hn z hz.2)).neg.continuousWithinAt
  have hne : (D \ V).Nonempty := by
    let z : ℂ := r/2
    have he : ‖z‖ = r/2 := by simp [z,abs_of_pos hr]
    have hz := mem_closedBall_zero_iff.mpr he.le
    refine ⟨c.e.symm z,mem_image_of_mem _ hz,?_⟩
    rintro ⟨w,hw,heq⟩
    have he' := c.e.symm.injOn (hh (ball_subset_closedBall hw)) (hh hz) heq
    exact (mem_ball_zero_iff.mp hw).ne (he' ▸ he)
  obtain ⟨C,hC⟩ := (hD.diff ho).bddAbove_image hcont
  refine ⟨C,fun R hR => ?_⟩
  have hi (z : X) (hz : z ∈ B) : z ∈ inside f R := (hc hz).1.1.trans hR
  have hB (z : X) (hz : z ∈ B) : HarmonicGerm (P.green R) z := by
    simpa using P.green_harmonic_near hR (hi z hz) (hc hz).2.2
  have hcont' := (P.green_continuous hR).mono
    (show D \ V ⊆ sublevel f R from fun _ hz => subset (hi _ (hDB hz.1)))
  let w := P.green R + P.l
  obtain ⟨y,hy,hmin⟩ := (hD.diff ho).exists_isMinOn hne
    (show ContinuousOn w (D \ V) from hcont'.add
      (fun z hz => (P.cont z (hn z hz.2)).continuousWithinAt))
  let m := w y
  have hm : m ≤ 0 := P.green_upper hR (subset (hi _ (hDB hy.1))) (hn y hy.2)
  have houter (x : X) (hx : x ∈ sublevel f R) (h : x ∉ V) : m ≤ P.green R x := by
    let S := sublevel f R \ V
    have hs : IsCompact S := (P.compact R).diff ho
    have hcon : ContinuousOn ((fun _ => 0) - w) S := continuousOn_const.sub
      (((P.green_continuous hR).mono sdiff_subset).add
      (fun z hz => (P.cont z (hn z hz.2)).continuousWithinAt))
    have hle : 0 - w x ≤ -m := by
      refine lower_le_on_compact hs hcon ?_ (show x ∈ S from ⟨hx,h⟩)
      intro z hz hz'
      change -m < 0 - w z at hz'
      have ht' : w z < w y := by change w z < m; linarith
      have hd : z ∉ D := fun hd => ht'.not_ge (hmin ⟨hd,hz.2⟩)
      have hzi : z ∈ inside f R := by
        rcases (show ‖f z‖ ≤ R from hz.1).eq_or_lt with he|he
        · have he' : w z = 0 := by
            simp [w,P.green_boundary hR he,P.outer z (hR.le.trans_eq he.symm)]
          linarith only [hm,hz',he']
        exact he
      refine ⟨?_,((HarmonicGerm.const 0).sub (P.green_outside hR hzi (hn z hz.2))).lower⟩
      filter_upwards [(P.opened R).mem_nhds hzi,hD.isClosed.isOpen_compl.mem_nhds hd]
        with t hi' hd'
      exact ⟨subset hi',fun hv => hd' (hVD hv)⟩
    change 0 - (P.green R x + P.l x) ≤ -m at hle
    linarith [P.nonpos x]
  have hglobal (x : X) (hx : x ∈ sublevel f R) : m ≤ P.green R x := by
    by_cases h : x ∈ V
    · have hle : 0 - P.green R x ≤ -m := by
        refine lower_le_on_compact hD (u:=(fun _ => 0) - P.green R)
          (continuousOn_const.sub (fun z hz => (hB z (hDB hz)).continuousAt.continuousWithinAt))
          ?_ (hVD h)
        intro z hz hz'
        have hv : z ∈ V := by
          by_contra hnv
          change -m < 0 - P.green R z at hz'
          linarith [houter z (subset (hi _ (hDB hz))) hnv]
        exact ⟨mem_of_superset (ho.mem_nhds hv) hVD,
          ((HarmonicGerm.const 0).sub (hB z (hDB hz))).lower⟩
      linarith
    exact houter _ hx h
  have hCy : -P.l y ≤ C := hC (mem_image_of_mem _ hy)
  have hmy : m = P.green R y + P.l y := rfl
  refine ⟨m,hm,?_,?_,hglobal⟩
  · have h := P.green_lower hR (subset (hi _ (hDB hy.1)))
    rw [barrier,max_eq_right (hc (hDB hy.1)).1.1.le] at h
    linarith
  let v := P.green R - (fun _ => m)
  have hhar := c.chart_harmonic ht
    (show ∀ z ∈ B, HarmonicGerm v z from fun z hz => (hB z hz).sub (HarmonicGerm.const m))
  obtain ⟨z,hz,he⟩ := hy.1
  have h := harnack_center hr hhar (fun a ha =>
    sub_nonneg.mpr (hglobal _ (subset (hi _ (mem_image_of_mem _ ha))))) hz
  simp only [Function.comp_apply,v,Pi.sub_apply,c.symm_zero,he] at h
  linarith

/-- A uniform choice of normalizing constants for all large levels. -/
structure Normalization (P : LogPole f p) where
  C : ℝ
  m : ℝ → ℝ
  bounds : ∀ R > P.s, m R ≤ 0 ∧ -m R ≤ Real.log R - Real.log P.s + C ∧
    P.green R p - m R ≤ 3 * C ∧ (∀ y ∈ sublevel f R, m R ≤ P.green R y)

theorem normalization_exists (P : LogPole f p) : Nonempty (Normalization P) := by
  obtain ⟨C,h⟩ := P.normalize
  choose! m hm using h
  exact ⟨⟨C,m,hm⟩⟩

namespace Normalization

variable {P : LogPole f p} (N : P.Normalization)

def v (N : P.Normalization) (R : ℝ) (z : X) := P.green R z - N.m R

omit [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X] in
theorem nonneg (hR : P.s < R) (hx : x ∈ sublevel f R) : 0 ≤ N.v R x :=
  sub_nonneg.mpr ((N.bounds R hR).2.2.2 x hx)

theorem harmonic_near (hR : P.s < R) (hx : x ∈ inside f R)
    {z : X} (hw : HarmonicGerm (P.weight z - P.weight x) x) :
    HarmonicGerm (N.v R + P.weight z) x := by
  refine ((P.green_harmonic_near hR hx hw).sub (HarmonicGerm.const (N.m R))).congr ?_
  filter_upwards with y
  simp only [Pi.add_apply,Pi.sub_apply,v]
  ring

theorem continuous (hR : P.s < R) : ContinuousOn (N.v R) (sublevel f R) :=
  (P.green_continuous hR).sub continuousOn_const

end Normalization

end LogPole

end KahlerRigidity.Liu.Curve
