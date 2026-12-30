import KahlerRigidity.CompactFactorProjectiveLine
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Complex projective space in the introductory statements

Use the projectivization of the vector space of homogeneous coordinates.
On the chart indexed by i we divide by the ith coordinate and delete it.
Transition functions divide by a nonvanishing linear or constant function.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Projectivization
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.ProjectiveCharts

abbrev Space (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)

variable {n : ℕ}

local notation "I" => Fin (n+1)
local notation "E" => (Fin n → ℂ)

def insert (i : I) (z : E) : I → ℂ :=
  Fin.insertNth (α:=fun _ => ℂ) i 1 z

@[simp] theorem insert_self (i : I) (z : E) : insert i z i = 1 :=
  Fin.insertNth_apply_same ..

@[simp] theorem insert_other (i : I) (z : E) (j : Fin n) :
    insert i z (i.succAbove j) = z j :=
  Fin.insertNth_apply_succAbove ..

theorem insert_nonzero (i : I) (z : E) : insert i z ≠ 0 := by
  intro he
  have h := congrFun he i
  simp at h

def point (i : I) (z : E) : Space n := Projectivization.mk ℂ (insert i z) (insert_nonzero i z)

def coords (i : I) (p : Space n) : E :=
  fun j => p.rep (i.succAbove j) / p.rep i

theorem point_mem_iff (i j : I) (z : E) :
    (point i z).rep j ≠ 0 ↔ insert i z j ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ (insert i z) (insert_nonzero i z)
  rw [point,← ha]
  simp [Units.smul_def]

theorem transition (i j : I) (z : E) (k : Fin n) :
    coords j (point i z) k = insert i z (j.succAbove k) / insert i z j := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ (insert i z) (insert_nonzero i z)
  rw [coords,point,← ha]
  simp only [Units.smul_def,Pi.smul_apply,smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero

theorem coords_point (i : I) (z : E) : coords i (point i z) = z := by
  funext j
  simp [transition]

theorem point_coords (i : I) {p : Space n} (hp : p.rep i ≠ 0) :
    point i (coords i p) = p := by
  refine Eq.trans ?_ (Projectivization.mk_rep p)
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(p.rep i)⁻¹,?_⟩
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [hp]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simp [coords,div_eq_inv_mul]

def patch (i : I) : PartialEquiv (Space n) E where
  toFun := coords i
  invFun := point i
  source := {p | p.rep i ≠ 0}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun z _ => (point_mem_iff i i z).mpr (by simp)
  left_inv' := fun _ hx => point_coords i hx
  right_inv' := fun z _ => coords_point i z

theorem patch_source (i j : I) :
    ((patch i).symm.trans (patch j)).source = {z | insert i z j ≠ 0} := by
  ext z
  change (z ∈ univ ∧ (point i z).rep j ≠ 0) ↔ _
  simp only [mem_univ,true_and,point_mem_iff,mem_ofPred_eq]

theorem insert_smooth (i j : I) (r : ℕ∞ω) : ContDiff ℂ r (fun z : E => insert i z j) := by
  rcases eq_or_ne j i with rfl | hj
  · simp only [insert_self]
    exact contDiff_const
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  simp only [insert_other]
  exact contDiff_apply ℂ ℂ k

theorem transition_smooth (i j : I) (r : ℕ∞ω) :
    ContDiffOn ℂ r ((patch i).symm.trans (patch j)) ((patch i).symm.trans (patch j)).source := by
  rw [patch_source]
  apply contDiffOn_pi.mpr
  intro k
  exact ((insert_smooth i (j.succAbove k) r).contDiffOn.div
    (insert_smooth i j r).contDiffOn (fun _ hz => hz)).congr fun z _ => transition i j z k

theorem exists_nonzero (p : Space n) : ∃ i, p.rep i ≠ 0 :=
  not_forall.mp fun h => p.rep_nonzero (funext h)

def index (p : Space n) : I := Classical.choose (exists_nonzero p)

def core (n : ℕ) : ChartedSpaceCore (Fin n → ℂ) (Space n) where
  atlas := range patch
  chartAt p := patch (index p)
  mem_chart_source p := Classical.choose_spec (exists_nonzero p)
  chart_mem_atlas p := mem_range_self _
  open_source := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [patch_source]
    exact isOpen_ne_fun (insert_smooth i j 1).continuous continuous_const
  continuousOn_toFun := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact (transition_smooth i j 1).continuousOn

scoped instance topology (n : ℕ) : TopologicalSpace (Space n) := (core n).toTopologicalSpace
scoped instance charts (n : ℕ) : ChartedSpace (Fin n → ℂ) (Space n) := (core n).toChartedSpace

def chart (i : I) : OpenPartialHomeomorph (Space n) E :=
  (core n).openPartialHomeomorph (patch i) (mem_range_self _)

theorem atlas_eq (n : ℕ) : atlas (Fin n → ℂ) (Space n) = range chart := by
  change (⋃ e, ⋃ h : e ∈ (core n).atlas, {(core n).openPartialHomeomorph e h}) = _
  ext e
  simp only [mem_iUnion,mem_singleton_iff,mem_range]
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨patch i,mem_range_self _,rfl⟩

open OpenPartialHomeomorph

scoped instance complexManifold (n : ℕ) (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin n → ℂ) r (Space n) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  rw [atlas_eq] at he he'
  obtain ⟨i,rfl⟩ := he
  obtain ⟨j,rfl⟩ := he'
  apply ContDiffOn.mono (s:=((chart i).symm ≫ₕ chart j).source) _ (fun _ h => h.1)
  exact transition_smooth i j r

theorem chart_mem (i : I) : chart i ∈ atlas E (Space n) :=
  (atlas_eq n).symm ▸ mem_range_self i

@[simp] theorem chart_target (i : I) : (chart i).target = univ := rfl

@[simp] theorem chart_inv (i : I) (z : E) : (chart i).symm z = point i z := rfl

end KahlerRigidity.ProjectiveCharts
