import KahlerRigidity.RichbergImplicit
import Mathlib.Topology.LocallyFinite

/-!
# Locally finite gluing of approximations

Only finitely many closed supports meet a given point. Nearby, the
same list of branches is sufficient, since a branch which has left
its support contributes exactly zero to the level equation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Filter
open scoped ContDiff Topology

namespace KahlerRigidity.Richberg

structure Patches {X : Type*} [TopologicalSpace X] (V : X → ℝ) (ι : Type*) where
  support : ι → Set X
  domain : ι → Set X
  scale : ι → ℝ
  branch : ι → X → ℝ
  locallyFinite : LocallyFinite support
  closed : ∀ i, IsClosed (support i)
  inside : ∀ i, support i ⊆ domain i
  isOpen : ∀ i, IsOpen (domain i)
  positive : ∀ i, 0 < scale i
  bounded : ∀ i, ∀ y ∈ domain i, branch i y ≤ V y + 1
  inactive : ∀ i, ∀ y ∈ domain i, y ∉ support i → branch i y ≤ V y
  covers : ∀ x, ∃ i, x ∈ support i ∧ 1 < scale i * (branch i x - V x)

namespace Patches

variable {X ι : Type*} [TopologicalSpace X] {V : X → ℝ} (A : Patches V ι)

def indices (x : X) : Finset ι := (A.locallyFinite.point_finite x).toFinset

@[simp] theorem mem_indices (x : X) (i : ι) :
    i ∈ A.indices x ↔ x ∈ A.support i := Set.Finite.mem_toFinset _

theorem mem_domain (x : X) (i : A.indices x) : x ∈ A.domain i :=
  A.inside i ((A.mem_indices x i).mp i.property)

def rates (x : X) (i : A.indices x) : ℝ := A.scale i

def values (x y : X) (i : A.indices x) : ℝ := A.branch i y

theorem rates_pos (x : X) (i : A.indices x) : 0 < A.rates x i := A.positive i

theorem solves (x : X) :
    ∃ t ∈ Icc (V x) (V x + 1), level (A.rates x) (A.values x x,t) = ramp 1 := by
  apply level_exists (A.rates_pos x) (fun i => A.bounded _ x (A.mem_domain x i))
  obtain ⟨i,hi,ht⟩ := A.covers x
  exact ⟨⟨i,(A.mem_indices x i).mpr hi⟩,ht⟩

def glue (x : X) : ℝ := (A.solves x).choose

theorem bounds (x : X) : A.glue x ∈ Icc (V x) (V x + 1) :=
  (A.solves x).choose_spec.1

theorem level_eq (x : X) : level (A.rates x) (A.values x x,A.glue x) = ramp 1 :=
  (A.solves x).choose_spec.2

def contribution (y : X) (i : ι) : ℝ :=
  ramp (A.scale i * (A.branch i y - A.glue y))

theorem level_sum (x y : X) :
    level (A.rates x) (A.values x y,A.glue y) =
      ∑ i ∈ A.indices x, A.contribution y i := by
  change (∑ i : A.indices x, A.contribution y i.val) = _
  exact Finset.sum_attach (A.indices x) (A.contribution y)

theorem level_near (x : X) :
    ∀ᶠ y in 𝓝 x, level (A.rates x) (A.values x y,A.glue y) = ramp 1 := by
  have ho : ∀ᶠ y in 𝓝 x, ∀ i : A.indices x, y ∈ A.domain i :=
    eventually_all.mpr fun i => (A.isOpen i).eventually_mem (A.mem_domain x i)
  filter_upwards [A.locallyFinite.eventually_subset A.closed x,ho] with y hy hdom
  rw [A.level_sum, ← A.level_eq y,A.level_sum]
  symm
  apply Finset.sum_subset
  · exact fun i hi => (A.mem_indices x i).mpr (hy ((A.mem_indices y i).mp hi))
  · intro i hi hiy
    have h : A.branch i y ≤ A.glue y :=
      (A.inactive i y (hdom ⟨i,hi⟩) (mt (A.mem_indices y i).mpr hiy)).trans (A.bounds y).1
    exact ramp_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (A.positive i).le (sub_nonpos.mpr h))

end Patches

end KahlerRigidity.Richberg
