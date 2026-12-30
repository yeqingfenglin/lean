/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,

PoincareLib/Geometry/Riemannian/Splitting/ParallelPrimitive/Global.lean.
-/
import KahlerRigidity.ExtremalSplitSheaf

/-!
# Continuation of admissible parallel fields

The radial frames give one open cover on which each admissible germ
has a unique extension to the entire neighborhood. Apply continuation
on the simply connected manifold to a prescribed nonzero germ.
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

variable {k : ℕ} {T : CovariantTensorEvaluation m X (k+1)}
variable (P : Potential D) (hc : P.Coercive)
  (hT : IsSmoothCovariantTensor T) (hs : P.Supported T)
  (hp : D.covariantTensorDerivative T = 0)

include hc hT hs hp

theorem locally_bijective (x : X) :
    ∃ U : Opens (TopCat.of X), x ∈ U ∧ ∀ y (hy : y ∈ U),
      Function.Bijective ((presheaf D T).germ U y hy) := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) X
  obtain ⟨F⟩ := radial_frame D x
  let U : Opens (TopCat.of X) := ⟨connectedComponentIn F.U x,F.isOpen.connectedComponentIn⟩
  have hsub : (U : Set X) ⊆ F.U := connectedComponentIn_subset _ _
  refine ⟨U,mem_connectedComponentIn F.mem,fun y hy =>
    ⟨germ_injective D T U isPreconnected_connectedComponentIn y hy,?_⟩⟩
  intro a
  obtain ⟨V,hyV,s,he⟩ := (presheaf D T).exists_germ_eq a
  obtain ⟨v,hv⟩ := F.onto y (hsub hy) (s.val ⟨y,hyV⟩)
  have ha : Admissible (g := g) T x v := by
    apply (F.admissible (hsub hy) hT hp v).mp
    rw [hv,←extend_apply V s.val hyV]
    exact (extend_spec D T s.property y hyV).2.2
  let t : (presheaf D T).obj (op U) :=
    ⟨fun z => F.field v z,predicate_of_map D T U (F.field v) (fun z hz =>
      ⟨F.smooth v z (hsub hz),F.parallel P hc hT hs hp ha (hsub hz),
        (F.admissible (hsub hz) hT hp v).mpr ha⟩)⟩
  exact ⟨t,(germ_eq_of_value_eq D T hy hyV t s hv).trans he⟩

theorem exists_parallel [SimplyConnectedSpace X] (p : X) (v : TX p)
    (hv : Admissible (g := g) T p v) :
    ∃ W : TM, ContMDiff IR ((IR).prod IR) ∞ (T% W) ∧
      (∀ x a, D.connection W x a = 0) ∧ W p = v := by
  let : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin m)) X
  obtain ⟨F⟩ := radial_frame D p
  let U : Opens (TopCat.of X) := ⟨F.U,F.isOpen⟩
  let s : (presheaf D T).obj (op U) :=
    ⟨fun z => F.field v z,predicate_of_map D T U (F.field v) (fun z hz =>
      ⟨F.smooth v z hz,F.parallel P hc hT hs hp hv hz,
        (F.admissible hz hT hp v).mpr hv⟩)⟩
  obtain ⟨t,hts⟩ := Poincare.Topology.exists_globalSection_of_locally_bijective_germ
    (predicate D T) (locally_bijective P hc hT hs hp) p ((presheaf D T).germ U p F.mem s)
  have h (x : X) := extend_spec D T t.property x (by trivial)
  refine ⟨extend ⊤ t.val,fun x => (h x).1.self_of_nhds,fun x => (h x).2.1,?_⟩
  obtain ⟨O,hpO,_,_,heq⟩ := (presheaf D T).germ_eq p (by trivial) F.mem t s hts
  have he := congrArg (fun a : (presheaf D T).obj (op O) => a.val ⟨p,hpO⟩) heq
  rw [extend_apply ⊤ t.val (by trivial)]
  exact he.trans (F.center v)

end Admissible

end KahlerRigidity.ExtremalSplit
