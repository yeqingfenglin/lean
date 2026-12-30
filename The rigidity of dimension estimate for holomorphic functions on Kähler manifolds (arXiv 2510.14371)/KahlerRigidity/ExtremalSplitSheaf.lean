/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Splitting/ParallelPrimitive/Global/Sections.lean.
-/
import KahlerRigidity.ExtremalSplitFlat
import PoincareLib.Geometry.Riemannian.Splitting.ParallelPrimitive.Global

/-!
# The sheaf of parallel fields in the image of a parallel tensor

A germ is determined by its value, by metric compatibility. This
continues to hold when the fields are restricted to the admissible
ones produced by contractions of a fixed tensor.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y


open TopologicalSpace CategoryTheory Opposite Bundle

namespace Admissible

variable {k : ℕ}
variable (D : LeviCivitaData g) (T : CovariantTensorEvaluation m X (k+1))

def AtPoint (V : TM) (x : X) : Prop :=
  SmoothField V x ∧ (∀ a, D.connection V x a = 0) ∧ Admissible (g := g) T x (V x)

def prelocal : TopCat.PrelocalPredicate (fun x : TopCat.of X => TX (show X from x)) where
  pred {U} f := ∃ V : TM, (∀ y ∈ U, AtPoint D T V y) ∧ ∀ y : U, V y = f y
  res {U V} i f hf := by
    obtain ⟨W,hW,he⟩ := hf
    exact ⟨W,fun y hy => hW y (i.le hy),fun y => he ⟨y,i.le y.property⟩⟩

def predicate : TopCat.LocalPredicate (fun x : TopCat.of X => TX (show X from x)) :=
  (prelocal D T).sheafify

abbrev presheaf := (TopCat.subsheafToTypes (predicate D T)).presheaf

def extend (U : Opens (TopCat.of X)) (f : (y : U) → TX (show X from y.1)) : TM := by
  classical
  exact fun x => if h : x ∈ U then f ⟨x,h⟩ else 0

omit [IsManifold (𝓡 m) ∞ X] in
theorem extend_apply (U : Opens (TopCat.of X)) (f : (y : U) → TX (show X from y.1))
    {x : X} (hx : x ∈ U) : extend U f x = f ⟨x,hx⟩ := by
  simp [extend,hx]

theorem extend_spec {U : Opens (TopCat.of X)} {f : (y : U) → TX (show X from y.1)}
    (hf : (predicate D T).pred f) (x : X) (hx : x ∈ U) :
    AtPoint D T (extend U f) x := by
  obtain ⟨V,hxV,i,W,hW,he⟩ := hf ⟨x,hx⟩
  have h : extend U f =ᶠ[𝓝 x] W := by
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    rw [extend_apply U f (i.le hy)]
    exact (he ⟨y,hy⟩).symm
  obtain ⟨hs,hp,ha⟩ := hW x hxV
  have hV : SmoothField (extend U f) x := by
    filter_upwards [hs,h.eventuallyEq_nhds] with y hy hy'
    apply hy.congr_of_eventuallyEq
    filter_upwards [hy'] with z hz
    simp only [hz]
  refine ⟨hV,fun a => ?_,?_⟩
  · rw [D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hV.self_of_nhds.mdifferentiableAt (by simp))
      (hs.self_of_nhds.mdifferentiableAt (by simp)) (by simp) h,hp]
  · rw [h.self_of_nhds]
    exact ha

theorem predicate_of_map (U : Opens (TopCat.of X)) (V : TM)
    (h : ∀ x ∈ U, AtPoint D T V x) :
    (predicate D T).pred (fun y : U => V y) :=
  TopCat.PrelocalPredicate.sheafifyOf ⟨V,h,fun _ => rfl⟩

theorem unique (U : Opens (TopCat.of X)) (hU : IsPreconnected (U : Set X))
    {V W : TM} (hV : ∀ y ∈ U, AtPoint D T V y) (hW : ∀ y ∈ U, AtPoint D T W y)
    {x : X} (hx : x ∈ U) (he : V x = W x) : ∀ y ∈ U, V y = W y := by
  have hpair {A B : TM} (hA : ∀ y ∈ U, AtPoint D T A y)
      (hB : ∀ y ∈ U, AtPoint D T B y) (y : X) (hy : y ∈ U) :
      g.inner y (A y) (B y) = g.inner x (A x) (B x) := by
    let q := fun z => g.inner z (A z) (B z)
    have hs : ContMDiffOn IR R ∞ q U := fun z hz =>
      (Filter.Eventually.self_of_nhds (inner_reg g (hA z hz).1 (hB z hz).1)).contMDiffWithinAt
    have hd (z : X) (hz : z ∈ U) :
        mvfderiv IR q z = mvfderiv IR (fun _ => q x) z := by
      ext a
      unfold q
      rw [inner_derivative D (hA z hz).1 (hB z hz).1,(hA z hz).2.1,(hB z hz).2.1]
      simp [mvfderiv_const]
    exact ParallelPrimitive.eqOn_of_mvfderiv_eq U hU hs contMDiffOn_const hd hx rfl hy
  intro y hy
  by_contra hn
  have hp := g.pos y _ (sub_ne_zero.mpr hn)
  simp only [map_sub,sub_apply,hpair hV hV y hy,hpair hV hW y hy,
    hpair hW hV y hy,hpair hW hW y hy,he,sub_self,lt_self_iff_false] at hp

theorem germ_eq_of_value_eq {U V : Opens (TopCat.of X)} {x : X}
    (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (presheaf D T).obj (op U)) (t : (presheaf D T).obj (op V))
    (heq : s.val ⟨x,hxU⟩ = t.val ⟨x,hxV⟩) :
    (presheaf D T).germ U x hxU s = (presheaf D T).germ V x hxV t := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) X
  let O : Opens (TopCat.of X) :=
    ⟨connectedComponentIn ((U : Set X) ∩ V) x,(U.isOpen.inter V.isOpen).connectedComponentIn⟩
  have hsub : (O : Set X) ⊆ (U : Set X) ∩ V := connectedComponentIn_subset _ _
  have hxo : x ∈ O := mem_connectedComponentIn ⟨hxU,hxV⟩
  let iU : O ⟶ U := homOfLE (fun _ hy => (hsub hy).1)
  let iV : O ⟶ V := homOfLE (fun _ hy => (hsub hy).2)
  have h := unique D T O isPreconnected_connectedComponentIn
    (fun y hy => extend_spec D T s.property y (iU.le hy))
    (fun y hy => extend_spec D T t.property y (iV.le hy)) hxo (by
      rwa [extend_apply U s.val hxU,extend_apply V t.val hxV])
  apply (presheaf D T).germ_ext O hxo iU iV
  apply Subtype.ext
  funext y
  have hy := h y y.property
  rw [extend_apply U s.val (iU.le y.property),extend_apply V t.val (iV.le y.property)] at hy
  exact hy

theorem germ_injective (U : Opens (TopCat.of X)) (hU : IsPreconnected (U : Set X))
    (x : X) (hx : x ∈ U) : Function.Injective ((presheaf D T).germ U x hx) := by
  intro s t hst
  have he : s.val ⟨x,hx⟩ = t.val ⟨x,hx⟩ := by
    obtain ⟨O,hxO,_,_,hres⟩ := (presheaf D T).germ_eq x hx hx s t hst
    exact congrArg (fun a : (presheaf D T).obj (op O) => a.val ⟨x,hxO⟩) hres
  have h := unique D T U hU (extend_spec D T s.property) (extend_spec D T t.property)
    hx (by rwa [extend_apply U s.val hx,extend_apply U t.val hx])
  apply Subtype.ext
  funext y
  have hy := h y y.property
  rw [extend_apply U s.val y.property,extend_apply U t.val y.property] at hy
  exact hy

end Admissible

end KahlerRigidity.ExtremalSplit
