import KahlerRigidity.FiniteCoordinates

/-!
# From separation on a dense set to finite covers of the manifold

Separation is needed only for pairs of regular points over a dense set
of target values. Perturbation controls the regular points of every
fiber. Over a dense open subset the original map is a finite proper
covering, and there are no critical preimages there.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter Set
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

variable {n k d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ,E)

namespace GrowthFieldGenerators

variable (B : GrowthFieldGenerators n d p)

open MeasureTheory

/-- On this set all regular preimages can be told apart by functions
of polynomial growth. -/
def separated : Set E := {z | ∀ x y, B.f x = z → B.f y = z →
  x ∈ HolomorphicImage.regular B.f → y ∈ HolomorphicImage.regular B.f →
  SameValues n p x y → x = y}

omit [IsManifold Iₙ 1 X] in
/-- Pointwise output of interpolation on a single regular fiber. -/
def Interpolates (x : X) : Prop :=
  ∃ f ∈ O n p (d*(n+2)-n), f x = 1 ∧ ∀ y, B.f y = B.f x → y ≠ x → f y = 0

omit [IsManifold Iₙ 1 X] in
theorem separated_of_interpolation {z : E}
    (h : ∀ x, B.f x = z → x ∈ HolomorphicImage.regular B.f → B.Interpolates x) :
    z ∈ B.separated := by
  intro x y hx hy hr _ he
  by_contra hn
  obtain ⟨f,hf,h1,h0⟩ := h x hx hr
  exact one_ne_zero ((h1.symm.trans (he _ _ hf)).trans (h0 y (hy.trans hx.symm) (Ne.symm hn)))

variable {B} (hsep : Dense B.separated)

include hsep

theorem actual_regular_bound (z : E) :
    (HolomorphicImage.regular B.f ∩ B.f ⁻¹' {z}).Finite ∧
      (HolomorphicImage.regular B.f ∩ B.f ⁻¹' {z}).ncard ≤ B.k := by
  refine finite_ncard_of_lists fun {r} a ha => ?_
  have hn := nearby_regular_values (differentiable_of_coordinates B.coordinates)
    continuous_id (z := z) (a := fun i => (a i).val) (fun i => (a i).2.2)
    (fun i => (a i).2.1) (Subtype.val_injective.comp ha)
  obtain ⟨w,hw,c,hc,hr,hi⟩ := hsep.inter_nhds_nonempty hn
  refine B.sharp_sheets (z := w) (a := c) ⟨hc,hr,?_⟩
  intro i j hij he
  exact hij (hi (hw _ _ (hc i) (hc j) (hr i) (hr j) he))

theorem actual_finite_ae [SecondCountableTopology X] :
    ∀ᵐ z : E ∂volume, (B.f ⁻¹' {z}).Finite ∧ (B.f ⁻¹' {z}).ncard ≤ B.k := by
  filter_upwards [HolomorphicImage.regular_fibers_ae
    (differentiable_of_coordinates B.coordinates)] with z hz
  simpa only [inter_eq_right.mpr hz] using actual_regular_bound hsep z

/-- Regular points above the stipulated dense set are dense on X. -/
theorem dense_separated_points :
    Dense (HolomorphicImage.regular B.f ∩ B.f ⁻¹' B.separated) := by
  have hf := differentiable_of_coordinates B.coordinates
  refine dense_iff_inter_open.mpr fun W ho hw => ?_
  obtain ⟨x,hx,hr⟩ := dense_iff_inter_open.mp B.regular W ho hw
  obtain ⟨_,hz,y,hy,rfl⟩ := hsep.inter_nhds_nonempty
    (HolomorphicImage.image_mem_nhds hf hr ((ho.inter
      (HolomorphicImage.regular_open hf)).mem_nhds ⟨hx,hr⟩))
  exact ⟨y,hy.1,hy.2,hz⟩

/-- Closedness of a finite union of graphs extends exhaustion to
all points, even those initially allowed to be critical. -/
theorem Branches.actual {U : Set E} {s : Fin k → E → X}
    (ho : IsOpen U) (hs : B.Branches U s) (x : X) (hx : B.f x ∈ U) :
    ∃ i, x = s i (B.f x) := by
  have hf := (differentiable_of_coordinates B.coordinates).continuous
  by_contra! hn
  have hne : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ s i (B.f y) := by
    refine eventually_all.mpr fun i => ?_
    have hc : ContinuousAt (fun y => dist y (s i (B.f y))) x :=
      continuousAt_id.dist ((hs.1 i _ hx).continuousAt.comp hf.continuousAt)
    exact (hc.eventually_ne (dist_ne_zero.mpr (hn i))).mono fun _ h =>
      dist_ne_zero.mp h
  obtain ⟨y,⟨hy,hz⟩,hu,hny⟩ := (dense_separated_points hsep).inter_nhds_nonempty
    (inter_mem (hf.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)) hne)
  obtain ⟨i,hi⟩ := hs.2.2.2.2 y hu
  exact hny i (hz y _ rfl (hs.2.1 _ hu _) hy (hs.2.2.1 _ hu _) hi)

theorem regular_over_sheetLocus :
    B.f ⁻¹' B.sheetLocus ⊆ HolomorphicImage.regular B.f := by
  rintro x ⟨U,hu,ho,k,_,s,hs⟩
  obtain ⟨i,hi⟩ := Branches.actual hsep ho hs x hu
  exact hi.symm ▸ hs.2.2.1 _ hu i

theorem actual_sections : FiniteSectionsOn B.f B.sheetLocus B.k := by
  rintro z ⟨U,hu,ho,k,_,s,hs⟩
  have hk : k ≤ B.k := by
    refine B.sharp_sheets (z := z) (a := fun i => s i z)
      ⟨hs.2.1 z hu,hs.2.2.1 z hu,fun i j hij he => hij (hs.2.2.2.1 z hu ?_)⟩
    exact funext fun t => he _ _ (B.growth t)
  refine ⟨U,hu,ho,k,hk,s,fun i y hy => (hs.1 i y hy).continuousAt.continuousWithinAt,
    hs.2.1,?_,Branches.actual hsep ho hs⟩
  exact fun w hw _ _ he => hs.2.2.2.1 w hw (congrArg B.extra he)

theorem actual_covering : IsCoveringMapOn B.f B.sheetLocus :=
  (actual_sections hsep).covering (differentiable_of_coordinates B.coordinates).continuous

open private proper_restrict from KahlerRigidity.FiniteCoordinates

theorem actual_proper : IsProperMap (B.sheetLocus.restrictPreimage B.f) := by
  have hf := (differentiable_of_coordinates B.coordinates).continuous
  exact proper_restrict hf B.sheetLocus_open (fun _ => (actual_sections hsep).compact_preimage hf)

theorem actual_injective : InjOn B.graphMap (B.f ⁻¹' B.sheetLocus) := by
  intro x hx y hy he
  have hz : B.f x = B.f y := congrArg Prod.fst he
  have hu : B.extra x = B.extra y := congrArg Prod.snd he
  obtain ⟨U,hx',ho,k,_,s,hs⟩ := hx
  obtain ⟨i,hi⟩ := Branches.actual hsep ho hs x hx'
  obtain ⟨j,hj⟩ := Branches.actual hsep ho hs y (hz ▸ hx')
  rw [← hz] at hj
  have hij : i = j := hs.2.2.2.1 _ hx'
    ((congrArg B.extra hi.symm).trans (hu.trans (congrArg B.extra hj)))
  subst j
  exact hi.trans hj.symm

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
