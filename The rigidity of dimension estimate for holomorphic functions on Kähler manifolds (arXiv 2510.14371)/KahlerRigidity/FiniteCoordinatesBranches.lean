import KahlerRigidity.HighGrowthField
import KahlerRigidity.FiniteCoordinatesCover

/-!
# Simultaneous holomorphic branches of all polynomial-growth functions

Choose a maximal family of regular sheets over an arbitrary open target
set, distinguished by the polynomial-growth algebra. They persist over
an open patch. Density of regular points and continuity then recover the
values at *all* points above the patch, including critical ones.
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

private theorem holomorphic_section {f : X → E} (hf : MDifferentiable Iₙ Iₙ f)
    {s : E → X} {z : E} (hs : ContinuousAt s z)
    (hr : s z ∈ HolomorphicImage.regular f) (he : ∀ᶠ w in 𝓝 z, f (s w) = w) :
    MDifferentiableAt Iₙ Iₙ s z := by
  obtain ⟨U,hu,hU,hd⟩ := inverse_branch_of_regular hf hr
  rw [he.self_of_nhds] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [he,hs.eventually_mem (U.open_source.mem_nhds hu)] with w hw hsw
  have h : U (s w) = w := (hU hsw).symm.trans hw
  exact (U.left_inv hsw).symm.trans (congrArg U.symm h)

/-- Branches of the original tuple that recover every value in every
growth order, with a single branch label working for all orders. -/
def Branches (U : Set E) (s : Fin k → E → X) : Prop :=
  (∀ i, ∀ z ∈ U, MDifferentiableAt Iₙ Iₙ (s i) z) ∧
  (∀ z ∈ U, ∀ i, B.f (s i z) = z) ∧
  (∀ z ∈ U, ∀ i, s i z ∈ HolomorphicImage.regular B.f) ∧
  (∀ z ∈ U, Function.Injective (fun i => B.extra (s i z))) ∧
  ∀ x, B.f x ∈ U → ∃ i, SameValues n p x (s i (B.f x))

omit [IsManifold Iₙ 1 X] in
private theorem exhaust_fiber {U : Set E} (ho : IsOpen U)
    {s : Fin k → E → X} (hc : ∀ i, ∀ z ∈ U, ContinuousAt (s i) z)
    (hr : ∀ y, B.f y ∈ U → y ∈ HolomorphicImage.regular B.f →
      ∃ i, SameValues n p y (s i (B.f y))) (x : X) (hx : B.f x ∈ U) :
    ∃ i, SameValues n p x (s i (B.f x)) := by
  by_contra! h
  unfold SameValues at h
  push Not at h
  choose l v hv hn using h
  have hf := (differentiable_of_coordinates B.coordinates).continuous
  have hne : ∀ᶠ y in 𝓝 x, ∀ i, v i y ≠ v i (s i (B.f y)) := by
    refine eventually_all.mpr fun i => ?_
    have hi := (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) (v i) from (hv i).1).continuous
    have hj := hi.continuousAt.comp (x := x) ((hc i _ hx).comp hf.continuousAt)
    exact (hi.continuousAt.sub hj).eventually_ne (sub_ne_zero.mpr (hn i)) |>.mono
      fun y hy => sub_ne_zero.mp hy
  obtain ⟨y,hy,hyu,hny⟩ := B.regular.inter_nhds_nonempty
    (inter_mem (hf.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)) hne)
  obtain ⟨i,he⟩ := hr y hyu hy
  exact hny i (he (l i) (v i) (hv i))

private theorem branches_of_maximal {V : Set E} (ho : IsOpen V)
    {w : E} (hw : w ∈ V) {a : Fin k → X}
    (ha : ∀ i, B.f (a i) = w) (hr : ∀ i, a i ∈ HolomorphicImage.regular B.f)
    (hi : Function.Injective (B.extra ∘ a))
    (hm : ∀ z ∈ V, ¬∃ c : Fin (k+1) → X, B.Sheets z c) :
    ∃ U : Set E, w ∈ U ∧ IsOpen U ∧ U ⊆ V ∧ ∃ s : Fin k → E → X, B.Branches U s := by
  have hf := differentiable_of_coordinates B.coordinates
  choose T ht he _ using fun i => inverse_branch_of_regular hf (hr i)
  let s : Fin k → E → X := fun i => (T i).symm
  have hw' (i) : w ∈ (T i).target := by
    rw [← ha i,he i (ht i)]
    exact (T i).map_source (ht i)
  have hs (i) : s i w = a i := by
    rw [← ha i,he i (ht i)]
    exact (T i).left_inv (ht i)
  have hc (i) : ContinuousAt (s i) w := (T i).continuousAt_symm (hw' i)
  have hnear : ∀ᶠ z in 𝓝 w, ∀ i, z ∈ (T i).target ∧ s i z ∈ HolomorphicImage.regular B.f := by
    refine eventually_all.mpr fun i => ?_
    have h' : s i w ∈ HolomorphicImage.regular B.f := hs i ▸ hr i
    exact ((T i).open_target.eventually_mem (hw' i)).and
      ((hc i).eventually_mem ((HolomorphicImage.regular_open hf).mem_nhds h'))
  have hinj : ∀ᶠ z in 𝓝 w, Function.Injective (fun i => B.extra (s i z)) := by
    have h : ∀ᶠ z in 𝓝 w, ∀ i j, i ≠ j → B.extra (s i z) ≠ B.extra (s j z) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => False.elim (h hij)
      have hc' (t) := B.continuous_extra.continuousAt.comp (hc t)
      have hne : B.extra (s i w) ≠ B.extra (s j w) := by
        rw [hs,hs]
        exact hi.ne hij
      exact ((hc' i).sub (hc' j)).eventually_ne (sub_ne_zero.mpr hne) |>.mono
        fun _ hn _ => sub_ne_zero.mp hn
    exact h.mono fun _ h' i j h'' => Classical.byContradiction fun he' => h' i j he' h''
  obtain ⟨U,hu,huo,hwu⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hw) (hnear.and hinj))
  have hc' (i) (z) (hz : z ∈ U) : ContinuousAt (s i) z :=
    (T i).continuousAt_symm ((hu hz).2.1 i).1
  have hu' (z) (hz : z ∈ U) (i) : B.f (s i z) = z := by
    have hz' := ((hu hz).2.1 i).1
    exact (he i ((T i).map_target hz')).trans ((T i).right_inv hz')
  refine ⟨U,hwu,huo,fun _ h => (hu h).1,s,?_,hu',fun _ hz i => ((hu hz).2.1 i).2,
    fun _ hz => (hu hz).2.2,B.exhaust_fiber huo hc' ?_⟩
  · intro i z hz
    exact holomorphic_section hf (hc' i z hz) ((hu hz).2.1 i).2
      ((huo.eventually_mem hz).mono fun y hy => hu' y hy i)
  · intro x hx hreg
    have h : B.Sheets (B.f x) (fun i => s i (B.f x)) := by
      refine ⟨hu' _ hx,fun i => ((hu hx).2.1 i).2,fun i j hij heq => hij ((hu hx).2.2 ?_)⟩
      exact funext fun t => heq _ _ (B.growth t)
    exact Sheets.exhausts B h (hm _ (hu hx).1) rfl hreg

/-- Target points around which one finite list of holomorphic sections
recovers all polynomial-growth functions. -/
def sheetLocus : Set E := {z | ∃ U : Set E, z ∈ U ∧ IsOpen U ∧
  ∃ r ≤ d^n, ∃ s : Fin r → E → X, B.Branches U s}

omit [IsManifold Iₙ 1 X] in
theorem sheetLocus_open : IsOpen B.sheetLocus := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨U,hz,ho,h⟩
  exact mem_of_superset (ho.mem_nhds hz) fun w hw => ⟨U,hw,ho,h⟩

theorem sheetLocus_dense : Dense B.sheetLocus := by
  classical
  refine dense_iff_inter_open.mpr fun V ho hne => ?_
  let S : ℕ → Prop := fun r => ∃ z ∈ V, ∃ a : Fin r → X, B.Sheets z a
  have h0 : S 0 := by
    obtain ⟨z,hz⟩ := hne
    exact ⟨z,hz,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let r := Nat.findGreatest S (d^n)
  have hr : S r := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨z,hz,a,ha⟩ := hr
  obtain ⟨w,hw,c,hc,hreg,hinj⟩ := B.fixed_sheets_near ha (ho.mem_nhds hz)
  have hm (y) (hy : y ∈ V) : ¬∃ a : Fin (r+1) → X, B.Sheets y a := by
    rintro ⟨a,h⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self r) (Sheets.bound B h) ⟨y,hy,a,h⟩
  obtain ⟨U,hu,huo,_,s,hs⟩ := B.branches_of_maximal ho hw hc hreg hinj hm
  exact ⟨w,hw,U,hu,huo,r,Sheets.bound B ha,s,hs⟩

theorem sheetLocus_preimage_dense : Dense (B.f ⁻¹' B.sheetLocus) := by
  refine dense_iff_inter_open.mpr fun V ho hne => ?_
  have hf := differentiable_of_coordinates B.coordinates
  obtain ⟨x,hx,hr⟩ := dense_iff_inter_open.mp B.regular V ho hne
  obtain ⟨_,hz,y,hy,rfl⟩ := B.sheetLocus_dense.inter_nhds_nonempty
    (HolomorphicImage.image_mem_nhds hf hr (ho.mem_nhds hx))
  exact ⟨y,hy,hz⟩

omit [IsManifold Iₙ 1 X] in
/-- Finite local sections descend to every factor between the
full growth algebra and the finite list of generators. -/
theorem finite_sections_of_factor {Y : Type*} [TopologicalSpace Y] {proj : X → Y}
    {P : Y → E} (hc : Continuous proj) (hs : Function.Surjective proj)
    (hp : ∀ x, P (proj x) = B.f x)
    (h1 : ∀ x y, proj x = proj y → B.extra x = B.extra y)
    (h2 : ∀ x y, SameValues n p x y → proj x = proj y) :
    FiniteSectionsOn P B.sheetLocus (d^n) := by
  rintro z ⟨U,hu,ho,r,hr,s,hc',hf,_,hi,he⟩
  refine ⟨U,hu,ho,r,hr,fun i => proj ∘ s i,?_,?_,?_,?_⟩
  · exact fun i w hw => (hc.continuousAt.comp (hc' i w hw).continuousAt).continuousWithinAt
  · exact fun w hw i => (hp _).trans (hf w hw i)
  · exact fun w hw i j h => hi w hw (h1 _ _ h)
  · intro y hy
    obtain ⟨x,rfl⟩ := hs y
    rw [hp] at hy ⊢
    obtain ⟨i,hi'⟩ := he x hy
    exact ⟨i,h2 _ _ hi'⟩

omit [IsManifold Iₙ 1 X] in
/-- The bound now covers even critical points, over the sheet locus. -/
theorem all_fiber_bound {z : E} (hz : z ∈ B.sheetLocus)
    {a : Fin k → X} (ha : ∀ i, B.f (a i) = z)
    (hi : ∀ i j, i ≠ j → ¬SameValues n p (a i) (a j)) : k ≤ d^n := by
  obtain ⟨U,hu,_,r,hr,s,_,_,_,_,he⟩ := hz
  have h (i) : ∃ j, SameValues n p (a i) (s j z) := by
    have h' := he (a i) (by rwa [ha])
    rwa [ha] at h'
  choose j hj using h
  have hinj : Function.Injective j := by
    intro t v htv
    by_contra hn
    apply hi t v hn
    intro l f hf
    rw [hj t l f hf,hj v l f hf,htv]
  simpa only [Fintype.card_fin] using
    (Fintype.card_le_of_injective _ hinj).trans (show Fintype.card (Fin r) ≤ d^n by simpa using hr)

omit [IsManifold Iₙ 1 X] in
/-- If the growth algebra separates points, the original map itself
has finite sections on the same open target set. -/
theorem finite_sections_of_separates
    (h : ∀ x y, SameValues n p x y → x = y) :
    FiniteSectionsOn B.f B.sheetLocus (d^n) :=
  B.finite_sections_of_factor (proj := id) continuous_id Function.surjective_id
    (fun _ => rfl) (fun _ _ he => congrArg B.extra he) h

end GrowthFieldGenerators

end KahlerRigidity.CheegerColding
