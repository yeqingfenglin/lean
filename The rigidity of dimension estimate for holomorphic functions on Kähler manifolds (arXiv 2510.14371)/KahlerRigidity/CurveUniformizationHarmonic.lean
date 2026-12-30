import KahlerRigidity.CurveUniformizationDisk
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Tactic.Ring

/-!
# Harmonic functions on a complex curve

A harmonic germ is a local real part. Lower solutions admit harmonic
supports from below. This formulation gives the strong maximum principle
directly from the maximum modulus theorem and is stable under finite maxima.
Centered charts transfer local harmonicity to and from planar disks.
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

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] {u v : X → ℝ} {x : X}

/-- A local real part of a holomorphic function. -/
def HarmonicGerm (u : X → ℝ) (x : X) : Prop :=
  ∃ f : X → ℂ, (∀ᶠ y in 𝓝 x, MDifferentiableAt I₁ Iℂ f y) ∧
    (∀ᶠ y in 𝓝 x, u y = (f y).re)

/-- A continuous lower solution in Perron's method will have a harmonic
supporting function from below at every interior point. -/
def LowerGerm (u : X → ℝ) (x : X) : Prop :=
  ∃ v : X → ℝ, HarmonicGerm v x ∧ u x = v x ∧ (∀ᶠ y in 𝓝 x, v y ≤ u y)

theorem HarmonicGerm.congr (hu : HarmonicGerm u x) (he : v =ᶠ[𝓝 x] u) : HarmonicGerm v x := by
  obtain ⟨f,hf,h⟩ := hu
  exact ⟨f,hf,he.trans h⟩

theorem HarmonicGerm.eventually (hu : HarmonicGerm u x) :
    ∀ᶠ y in 𝓝 x, HarmonicGerm u y := by
  obtain ⟨f,hf,h⟩ := hu
  filter_upwards [hf.eventually_nhds,h.eventually_nhds] with y hy hy'
  exact ⟨f,hy,hy'⟩

theorem HarmonicGerm.lower (hu : HarmonicGerm u x) : LowerGerm u x :=
  ⟨u,hu,rfl,Eventually.of_forall (fun _ => le_rfl)⟩

theorem HarmonicGerm.continuousAt (hu : HarmonicGerm u x) : ContinuousAt u x := by
  obtain ⟨f,hf,h⟩ := hu
  exact (Complex.continuous_re.continuousAt.comp hf.self_of_nhds.continuousAt).congr (h.mono fun _ hh => hh.symm)

theorem HarmonicGerm.const (a : ℝ) : HarmonicGerm (fun _ : X => a) x :=
  ⟨fun _ => a,Eventually.of_forall (fun _ => mdifferentiableAt_const),
    Eventually.of_forall (fun _ => rfl)⟩

theorem HarmonicGerm.add (hu : HarmonicGerm u x) (hv : HarmonicGerm v x) :
    HarmonicGerm (u + v) x := by
  obtain ⟨f,hf,h⟩ := hu
  obtain ⟨g,hg,k⟩ := hv
  exact ⟨f+g, (hf.and hg).mono (fun _ hy => hy.1.add hy.2),
    (h.and k).mono (fun _ hy => congrArg₂ (· + ·) hy.1 hy.2)⟩

theorem HarmonicGerm.sub (hu : HarmonicGerm u x) (hv : HarmonicGerm v x) :
    HarmonicGerm (u - v) x := by
  obtain ⟨f,hf,h⟩ := hu
  obtain ⟨g,hg,k⟩ := hv
  exact ⟨f-g, (hf.and hg).mono (fun _ hy => hy.1.sub hy.2),
    (h.and k).mono (fun _ hy => congrArg₂ (· - ·) hy.1 hy.2)⟩

theorem HarmonicGerm.const_mul (a : ℝ) (hu : HarmonicGerm u x) :
    HarmonicGerm (fun z => a * u z) x := by
  obtain ⟨f,hf,h⟩ := hu
  refine ⟨(fun _ => (a:ℂ)) * f, hf.mono (fun _ hy => mdifferentiableAt_const.mul hy),?_⟩
  filter_upwards [h] with z hz
  simp [hz]

theorem LowerGerm.support (hu : LowerGerm u x) (he : v x = u x)
    (hle : ∀ᶠ y in 𝓝 x, u y ≤ v y) : LowerGerm v x := by
  obtain ⟨w,hw,h,h'⟩ := hu
  exact ⟨w,hw,he.trans h,(h'.and hle).mono (fun _ hy => hy.1.trans hy.2)⟩

theorem LowerGerm.congr (hu : LowerGerm u x) (he : v =ᶠ[𝓝 x] u) : LowerGerm v x :=
  hu.support he.self_of_nhds (he.mono (fun _ h => h.ge))

theorem LowerGerm.max (hu : LowerGerm u x) (hv : LowerGerm v x) :
    LowerGerm (fun y => max (u y) (v y)) x := by
  rcases le_total (u x) (v x) with h|h
  · exact hv.support (max_eq_right h) (Eventually.of_forall (fun _ => le_max_right _ _))
  exact hu.support (max_eq_left h) (Eventually.of_forall (fun _ => le_max_left _ _))

theorem LowerGerm.sub (hu : LowerGerm u x) (hv : HarmonicGerm v x) : LowerGerm (u-v) x := by
  obtain ⟨w,hw,h,h'⟩ := hu
  exact ⟨w-v,hw.sub hv,congrArg (· - v x) h,h'.mono (fun _ hy => sub_le_sub_right hy _)⟩

theorem LowerGerm.add (hu : LowerGerm u x) (hv : HarmonicGerm v x) : LowerGerm (u+v) x := by
  obtain ⟨w,hw,h,h'⟩ := hu
  exact ⟨w+v,hw.add hv,congrArg (· + v x) h,h'.mono (fun _ hy => add_le_add_left hy _)⟩

/-- A chart centered at a point, expressed in one complex variable. -/
structure Centered (x : X) where
  e : OpenPartialHomeomorph X ℂ
  src : x ∈ e.source
  zero : e x = 0
  hol : ∀ y ∈ e.source, MDifferentiableAt I₁ Iℂ e y
  inv : ∀ z ∈ e.target, MDifferentiableAt Iℂ I₁ e.symm z

def centered [IsManifold I₁ 1 X] (x : X) : Centered x := by
  let a := chartAt E₁ x
  let L := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let b := L (a x)
  let e := a.transHomeomorph (L.toHomeomorph.trans (Homeomorph.subRight b))
  refine ⟨e,mem_chart_source _ _,sub_self _,?_,?_⟩
  · intro y hy
    have h : MDifferentiableAt I₁ I₁ a y :=
      mdifferentiableAt_atlas (I:=I₁) (e:=a) (chart_mem_atlas _ _) hy
    exact ((L.differentiable.sub_const b).mdifferentiable _).comp y h
  intro z hz
  have h : MDifferentiableAt I₁ I₁ a.symm (L.symm (z+b)) :=
    mdifferentiableAt_atlas_symm (I:=I₁) (e:=a) (chart_mem_atlas _ _) hz
  exact h.comp (f:=L.symm ∘ (fun z : ℂ => z+b)) z ((L.symm.differentiable.comp (differentiable_id.add_const b)).mdifferentiable z)

theorem HarmonicGerm.in_chart (hu : HarmonicGerm u x)
    {p : X} (c : Centered p) (hx : x ∈ c.e.source) :
    HarmonicAt (u ∘ c.e.symm) (c.e x) := by
  obtain ⟨f,hf,h⟩ := hu
  have ha : AnalyticAt ℂ (f ∘ c.e.symm) (c.e x) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [c.e.open_target.mem_nhds (c.e.map_source hx),
      (c.e.tendsto_symm hx).eventually hf] with z hz hd
    exact (hd.comp z (c.inv z hz)).differentiableAt
  have he : u ∘ c.e.symm =ᶠ[𝓝 (c.e x)] fun z => ((f ∘ c.e.symm) z).re :=
    (c.e.tendsto_symm hx).eventually h
  exact (harmonicAt_congr_nhds he).mpr ha.harmonicAt_re

theorem harmonic_pull {p : X} (c : Centered p) (hx : x ∈ c.e.source)
    {g : ℂ → ℝ} (hg : HarmonicAt g (c.e x)) : HarmonicGerm (g ∘ c.e) x := by
  obtain ⟨R,hR,hr⟩ := Metric.eventually_nhds_iff.mp hg.eventually
  have hh : HarmonicOnNhd g (ball (c.e x) R) := fun _ hz => hr (mem_ball.mp hz)
  obtain ⟨F,hF,he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hm := (c.e.continuousAt hx).eventually (ball_mem_nhds (c.e x) hR)
  refine ⟨F ∘ c.e,?_,hm.mono (fun _ hz => (he hz).symm)⟩
  filter_upwards [c.e.open_source.mem_nhds hx,hm] with y hy hf
  exact (hF _ hf).differentiableAt.comp_mdifferentiableAt (c.hol y hy)

theorem HarmonicGerm.max_principle [IsManifold I₁ 1 X] (hu : HarmonicGerm u x)
    (hm : IsLocalMax u x) : ∀ᶠ y in 𝓝 x, u y = u x := by
  let c := centered x
  obtain ⟨f,hf,h⟩ := hu
  have hd : ∀ᶠ z in 𝓝 (c.e x), DifferentiableAt ℂ (Complex.exp ∘ f ∘ c.e.symm) z := by
    filter_upwards [c.e.open_target.mem_nhds (c.e.map_source c.src),
      (c.e.tendsto_symm c.src).eventually hf] with z hz hd
    exact (hd.comp z (c.inv z hz)).differentiableAt.cexp
  have hmax : IsLocalMax (Norm.norm ∘ Complex.exp ∘ f ∘ c.e.symm) (c.e x) := by
    filter_upwards [(c.e.tendsto_symm c.src).eventually (h.and hm)] with z hz
    simp only [Function.comp_apply,Complex.norm_exp,c.e.left_inv c.src,← hz.1,← h.self_of_nhds]
    exact Real.exp_le_exp.mpr hz.2
  have he := Complex.eventually_eq_of_isLocalMax_norm hd hmax
  filter_upwards [c.e.open_source.mem_nhds c.src,(c.e.continuousAt c.src).eventually he,h]
    with y hy heq he'
  have ht := congrArg norm heq
  simp only [Function.comp_apply,c.e.left_inv hy,c.e.left_inv c.src,Complex.norm_exp,
    ← he',← h.self_of_nhds] at ht
  exact Real.exp_injective ht

theorem LowerGerm.max_principle [IsManifold I₁ 1 X] (hu : LowerGerm u x)
    (hm : IsLocalMax u x) : ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨v,hv,h,hle⟩ := hu
  have hmax : IsLocalMax v x := by
    filter_upwards [hle,hm] with y hy hy'
    exact (hy.trans hy').trans h.le
  filter_upwards [hv.max_principle hmax,hle,hm] with y he hy hy'
  exact le_antisymm hy' (h.le.trans (he.ge.trans hy))

/-- The comparison principle on compact sets. Interior lower supports
exclude a strict excess over all boundary values. -/
theorem lower_le_on_compact [ConnectedSpace X] [NoncompactSpace X] [IsManifold I₁ 1 X]
    {K : Set X} (hK : IsCompact K) (hu : ContinuousOn u K)
    {A : ℝ} (h : ∀ x ∈ K, A < u x → K ∈ 𝓝 x ∧ LowerGerm u x)
    (hx : x ∈ K) : u x ≤ A := by
  by_contra! hlt
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hu
  let S := K ∩ u ⁻¹' {u y}
  have hc : IsClosed S := hu.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have he : u z = u y := hz.2
    obtain ⟨hnh,hz'⟩ := h z hz.1 ((hlt.trans_le (hmax hx)).trans_eq he.symm)
    have hm : IsLocalMax u z := by
      filter_upwards [hnh] with w hw
      exact (hmax hw).trans_eq he.symm
    exact inter_mem hnh ((hz'.max_principle hm).mono fun _ hh => hh.trans he)
  have heq := IsClopen.eq_univ ⟨hc,ho⟩ (show S.Nonempty from ⟨y,hy,rfl⟩)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace X))
    ⟨by rw [← heq]; exact hK.of_isClosed_subset hc inter_subset_left⟩

namespace Centered

variable {p : X} (c : Centered p) {R : ℝ}

theorem target_zero : (0:ℂ) ∈ c.e.target := c.zero ▸ c.e.map_source c.src

theorem symm_zero : c.e.symm 0 = p := by rw [← c.zero,c.e.left_inv c.src]

theorem symm_tendsto : Tendsto c.e.symm (𝓝 0) (𝓝 p) := by
  rw [← c.zero]
  exact c.e.tendsto_symm c.src

theorem small_disk {S : Set X} (h : S ∈ 𝓝 p) :
    ∃ R : ℝ, 0 < R ∧ closedBall (0:ℂ) R ⊆ c.e.target ∧ c.e.symm '' closedBall 0 R ⊆ S := by
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.e.open_target.mem_nhds c.target_zero) (c.symm_tendsto.eventually h))
  exact ⟨R,hR,fun _ hz => (hr hz).1,image_subset_iff.mpr (fun _ hz => (hr hz).2)⟩

theorem compact_disk (hR : closedBall 0 R ⊆ c.e.target) :
    IsCompact (c.e.symm '' closedBall 0 R) :=
  (isCompact_closedBall 0 R).image_of_continuousOn (c.e.continuousOn_symm.mono hR)

theorem open_disk (hR : closedBall 0 R ⊆ c.e.target) :
    IsOpen (c.e.symm '' ball 0 R) :=
  c.e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hR)

theorem disk_nhds (hr : 0 < R) (hR : closedBall 0 R ⊆ c.e.target) :
    c.e.symm '' ball 0 R ∈ 𝓝 p :=
  (c.open_disk hR).mem_nhds ⟨0,mem_ball_self hr,c.symm_zero⟩

theorem chart_harmonic (hR : closedBall 0 R ⊆ c.e.target)
    (hu : ∀ y ∈ c.e.symm '' closedBall 0 R, HarmonicGerm u y) :
    HarmonicOnNhd (u ∘ c.e.symm) (closedBall 0 R) := by
  intro z hz
  have h := (hu _ (mem_image_of_mem _ hz)).in_chart c (c.e.map_target (hR hz))
  rwa [c.e.right_inv (hR hz)] at h

theorem in_center (hu : HarmonicGerm u p) : HarmonicAt (u ∘ c.e.symm) 0 := by
  rw [← c.zero]
  exact hu.in_chart c c.src

theorem of_center (hu : HarmonicAt (u ∘ c.e.symm) 0) : HarmonicGerm u p := by
  rw [← c.zero] at hu
  refine (harmonic_pull c c.src hu).congr ?_
  filter_upwards [c.e.open_source.mem_nhds c.src] with y hy
  simp [c.e.left_inv hy]

end Centered

end KahlerRigidity.Liu.Curve
