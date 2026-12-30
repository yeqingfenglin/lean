import KahlerRigidity.CurveUniformizationFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Gluing holomorphic roots across a branch point

Local choices of an nth root form a discrete fiber bundle. With a single
chart meeting each zero, transition functions only require division at
nonzero points. On a simply connected manifold a section is obtained by
lifting the identity. The discrete fiber ensures that the resulting root
is locally a constant root of unity times the prescribed local root.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Filter Set
open scoped Manifold Topology Bundle

namespace KahlerRigidity.Liu.Curve

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

abbrev Root (n : ℕ) := ↥(Polynomial.nthRootsFinset n (1:ℂ))

theorem card_root (hn : 0 < n) : Fintype.card (Root n) = n := by
  unfold Root
  rw [Fintype.card_coe]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

theorem root_pow (hn : 0 < n) (v : Root n) : v.val ^ n = 1 :=
  (Polynomial.mem_nthRootsFinset hn _).mp v.property

private def changeRoot (g : X → X → ℂ) (i j x : X) (v : Root n) : Root n :=
  if h : (v.val * g i x / g j x) ∈ Polynomial.nthRootsFinset n (1:ℂ)
    then ⟨_,h⟩ else v

omit [TopologicalSpace X] in
private theorem changeRoot_self (g : X → X → ℂ) (i x : X) (v : Root n) (hn : 0 < n) :
    changeRoot g i i x v = v := by
  unfold changeRoot
  split_ifs with h
  · rw [Polynomial.mem_nthRootsFinset hn] at h
    have hx : g i x ≠ 0 := by
      intro hx
      simp [hx,zero_pow hn.ne'] at h
    exact Subtype.ext (mul_div_cancel_right₀ _ hx)
  · rfl

variable {f : X → ℂ} {g : X → X → ℂ} {U : X → Set X}

omit [TopologicalSpace X] in
private theorem changeRoot_val (hn : 0 < n)
    (hroot : ∀ i, ∀ z ∈ U i, g i z ^ n = f z)
    {i j x : X} (hi : x ∈ U i) (hj : x ∈ U j) (hx : f x ≠ 0) (v : Root n) :
    (changeRoot g i j x v).val = v.val * g i x / g j x := by
  have h : (v.val * g i x / g j x) ∈ Polynomial.nthRootsFinset n (1:ℂ) := by
    rw [Polynomial.mem_nthRootsFinset hn,div_pow,mul_pow,root_pow hn,
      hroot i x hi,hroot j x hj,one_mul,div_self hx]
  simp [changeRoot,h]

omit [TopologicalSpace X] in
private theorem changeRoot_mul (hn : 0 < n)
    (hroot : ∀ i, ∀ z ∈ U i, g i z ^ n = f z)
    (hzero : ∀ i, ∀ z ∈ U i, f z = 0 → i = z)
    {i j x : X} (hi : x ∈ U i) (hj : x ∈ U j) (v : Root n) :
    (changeRoot g i j x v).val * g j x = v.val * g i x := by
  by_cases hx : f x = 0
  · rw [hzero i _ hi hx,hzero j _ hj hx,changeRoot_self g x x v hn]
  rw [changeRoot_val hn hroot hi hj hx,div_mul_cancel₀]
  exact fun h => hx ((hroot j x hj).symm.trans (by rw [h,zero_pow hn.ne']))

private def rootBundle (hn : 0 < n) (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x)
    (hroot : ∀ i, ∀ z ∈ U i, g i z ^ n = f z)
    (hzero : ∀ i, ∀ z ∈ U i, f z = 0 → i = z)
    (hg : ∀ i, ∀ z ∈ U i, ContinuousAt (g i) z) : FiberBundleCore X X (Root n) where
  baseSet := U
  isOpen_baseSet := hU
  indexAt := id
  mem_baseSet_at := hx
  coordChange := changeRoot g
  coordChange_self := fun i x _ v => changeRoot_self _ _ _ _ hn
  continuousOn_coordChange := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [changeRoot_self g i _ _ hn] using
        (continuous_snd.continuousOn (s:=((U i ∩ U i) ×ˢ (univ : Set (Root n)))))
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
    intro p hp
    have hf (q : X × Root n) (hq : q.1 ∈ U i ∩ U j) : f q.1 ≠ 0 :=
      fun he => hij ((hzero i _ hq.1 he).trans (hzero j _ hq.2 he).symm)
    have hgj : g j p.1 ≠ 0 :=
      fun h => hf p hp.1 ((hroot j _ hp.1.2).symm.trans (by rw [h,zero_pow hn.ne']))
    have hc : ContinuousAt (fun q : X × Root n => q.2.val * g i q.1 / g j q.1) p :=
      ((continuous_subtype_val.comp continuous_snd).continuousAt.mul
        ((hg i _ hp.1.1).comp continuousAt_fst)).div ((hg j _ hp.1.2).comp continuousAt_fst) hgj
    exact hc.continuousWithinAt.congr
      (fun q hq => changeRoot_val hn hroot hq.1.1 hq.1.2 (hf q hq.1) q.2)
      (changeRoot_val hn hroot hp.1.1 hp.1.2 (hf p hp.1) p.2)
  coordChange_comp := by
    intro i j k z hz v
    by_cases h : f z = 0
    · rw [hzero i _ hz.1.1 h,hzero j _ hz.1.2 h,hzero k _ hz.2 h,changeRoot_self g z z v hn,changeRoot_self g z z v hn]
    have hgj : g j z ≠ 0 :=
      fun he => h ((hroot j _ hz.1.2).symm.trans (by rw [he,zero_pow hn.ne']))
    apply Subtype.ext
    rw [changeRoot_val hn hroot hz.1.2 hz.2 h,changeRoot_val hn hroot hz.1.1 hz.1.2 h,
      changeRoot_val hn hroot hz.1.1 hz.2 h,div_mul_cancel₀ _ hgj]

local notation "E₁" => (Fin 1 → ℂ)

variable [ChartedSpace E₁ X]

/-- Gluing roots on a simply connected source. Near a zero, only the
chart centered at this zero is allowed to contain it. Hence the transition
factors are continuous even across the zero set. -/
theorem glue_roots [SimplyConnectedSpace X] (hn : 0 < n)
    (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x)
    (hroot : ∀ i, ∀ z ∈ U i, g i z ^ n = f z)
    (hzero : ∀ i, ∀ z ∈ U i, f z = 0 → i = z)
    (hg : ∀ i, ∀ z ∈ U i, MDifferentiableAt 𝓘(ℂ,E₁) 𝓘(ℂ,ℂ) (g i) z) :
    ∃ G : X → ℂ, MDifferentiable 𝓘(ℂ,E₁) 𝓘(ℂ,ℂ) G ∧ ∀ x, G x ^ n = f x := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E₁ X
  let B := rootBundle hn hU hx hroot hzero (fun i z hz => (hg i z hz).continuousAt)
  have hcov : IsCoveringMap B.proj := FiberBundle.isCoveringMap (F:=Root n) (E:=B.Fiber)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let v₀ : Root n := ⟨1,(Polynomial.mem_nthRootsFinset hn _).mpr (one_pow _)⟩
  obtain ⟨s,⟨_,hs⟩,_⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ ⟨x₀,v₀⟩ rfl
  have hproj (z : X) : (s z).proj = z := congrFun hs z
  let G (z : X) := (s z).snd.val * g z z
  refine ⟨G,?_,fun z => ?_⟩
  · intro x
    let v (z : X) := (B.localTriv x (s z)).2
    have hm : s x ∈ (B.localTriv x).source := by
      change (s x).proj ∈ U x
      rw [hproj]
      exact hx x
    have hv : ContinuousAt v x :=
      ((B.localTriv x).continuousOn.continuousAt
        ((B.localTriv x).open_source.mem_nhds hm) |>.comp s.continuous.continuousAt).snd
    have hc : ∀ᶠ z in 𝓝 x, v z = v x := hv.eventually
      ((isOpen_discrete ({v x} : Set (Root n))).mem_nhds (mem_singleton _))
    refine (mdifferentiableAt_const (c:=(v x).val) |>.mul (hg x x (hx x))).congr_of_eventuallyEq ?_
    filter_upwards [hc,(hU x).mem_nhds (hx x)] with z hz hzx
    change G z = (v x).val * g x z
    rw [← hz]
    have hl (p : B.TotalSpace) (hp : p.proj ∈ U x) :
        (B.localTriv x p).2.val * g x p.proj = p.snd.val * g p.proj p.proj :=
      changeRoot_mul hn hroot hzero (hx p.proj) hp p.snd
    have he := hl (s z) (by rw [hproj]; exact hzx)
    simpa only [G,v,hproj] using he.symm
  · unfold G
    rw [mul_pow,root_pow hn (s z).snd,hroot z z (hx z),one_mul]

/-- A normalized branch of a root near a nonzero value. Its algebraic
identity holds everywhere and differentiability is only used locally. -/
def unitRoot (n : ℕ) (c z : ℂ) : ℂ :=
  c ^ ((n:ℂ)⁻¹) * (z / c) ^ ((n:ℂ)⁻¹)

theorem unitRoot_pow (hn : 0 < n) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    unitRoot n c z ^ n = z := by
  rw [unitRoot,mul_pow,Complex.cpow_nat_inv_pow _ hn.ne',Complex.cpow_nat_inv_pow _ hn.ne',
    mul_div_cancel₀ _ hc]

theorem unitRoot_diff {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (unitRoot n c) z := by
  have h : ContinuousAt (fun z : ℂ => z / c) c := continuousAt_id.div_const c
  filter_upwards [h.eventually (Complex.isOpen_slitPlane.mem_nhds
    (show c/c ∈ Complex.slitPlane by rw [div_self hc]; exact Complex.one_mem_slitPlane))]
    with z hz
  exact differentiableAt_const _ |>.mul ((differentiableAt_id.div_const _).cpow_const hz)

/-- A local holomorphic root at the unique zero extends to a global root
on a simply connected source. -/
theorem global_root [SimplyConnectedSpace X] (hn : 0 < n)
    (hf : MDifferentiable 𝓘(ℂ,E₁) 𝓘(ℂ,ℂ) f) {p : X} (hz : ∀ z, f z = 0 → z = p)
    {r : X → ℂ} (hr : ∀ᶠ z in 𝓝 p, r z ^ n = f z ∧
      MDifferentiableAt 𝓘(ℂ,E₁) 𝓘(ℂ,ℂ) r z) :
    ∃ G : X → ℂ, MDifferentiable 𝓘(ℂ,E₁) 𝓘(ℂ,ℂ) G ∧ ∀ x, G x ^ n = f x := by
  have hlocal (x : X) : ∃ (s : Set X) (g : X → ℂ), IsOpen s ∧ x ∈ s ∧
      ∀ y ∈ s, g y ^ n = f y ∧ (f y = 0 → x = y) ∧
        MDifferentiableAt 𝓘(ℂ,E₁) 𝓘(ℂ,ℂ) g y := by
    by_cases h : f x = 0
    · obtain ⟨s,hsub,hs,hx⟩ := mem_nhds_iff.mp hr
      refine ⟨s,r,hs,(hz _ h).symm ▸ hx,fun y hy => ?_⟩
      exact ⟨(hsub hy).1,fun he => (hz _ h).trans (hz _ he).symm,(hsub hy).2⟩
    obtain ⟨s,hsub,hs,hx⟩ := mem_nhds_iff.mp
      ((hf x).continuousAt.eventually ((unitRoot_diff h n).and (eventually_ne_nhds h)))
    refine ⟨s,unitRoot n (f x) ∘ f,hs,hx, fun y hy =>
      ⟨unitRoot_pow hn h _,fun he => ((hsub hy).2 he).elim,?_⟩⟩
    exact (hsub hy).1.comp_mdifferentiableAt (hf y)
  choose s g hs hx h using hlocal
  exact glue_roots hn hs hx (fun i z hz => (h i z hz).1)
    (fun i z hz => (h i z hz).2.1) (fun i z hz => (h i z hz).2.2)

end KahlerRigidity.Liu.Curve
