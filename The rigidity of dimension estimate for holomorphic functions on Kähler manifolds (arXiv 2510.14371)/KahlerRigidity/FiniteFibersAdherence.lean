import KahlerRigidity.FiniteFibersOccupied
import KahlerRigidity.FiniteFibersHolomorphic

/-!
# The closure of regular evaluation over the good affine locus

Every branch meeting the closure lies locally in that closure. The
projection of all points of the closure missing from the evaluation
image has zero Lebesgue measure, by countably many branch charts.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open TopologicalSpace MvPolynomial
open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)


namespace Equations

variable {B} (M : B.Equations)
local notation "Pₙ" => MvPolynomial (Fin n) ℂ

def principal (P : MvPolynomial (Fin n) ℂ) : Set E := {z | eval z P ≠ 0}

theorem principal_open (P : MvPolynomial (Fin n) ℂ) : IsOpen (principal P) :=
  isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const

def attained (P : MvPolynomial (Fin n) ℂ) : Set B.affine :=
  closure (range M.affineMap) ∩ B.affineProjection ⁻¹' principal P

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem source_missing (e : OpenPartialHomeomorph B.affine E) (he : B.affineProjection = e)
    (ht : ∀ z ∈ e.target, eval z M.Q ≠ 0) {a : B.affine} (ha : a ∈ e.source)
    (hm : a ∉ range M.affineMap) : e a ∉ B.occupied e := by
  rintro ⟨x,hx,hfx⟩
  have hx' : x ∈ M.good := ⟨hx.2,ht _ (hfx.symm ▸ e.map_source ha)⟩
  exact hm ⟨⟨x,hx'⟩,e.injOn hx.1 ha (by rw [← he] at hfx ⊢; exact hfx)⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem meets_occupied (e : OpenPartialHomeomorph B.affine E) (he : B.affineProjection = e)
    {a : B.affine} (ha : a ∈ e.source) (hm : a ∈ closure (range M.affineMap))
    {A : Set E} (hA : A ∈ 𝓝 (e a)) : (A ∩ B.occupied e).Nonempty := by
  obtain ⟨_,⟨hx,hfx⟩,x,rfl⟩ := mem_closure_iff_nhds.mp hm _
    (inter_mem (e.open_source.mem_nhds ha) ((e.continuousAt ha).preimage_mem_nhds hA))
  rw [← he] at hfx
  exact ⟨B.f x,hfx,x,⟨hx,x.property.1⟩,rfl⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem full_chart {P : Pₙ} (e : OpenPartialHomeomorph B.affine E)
    (he : B.affineProjection = e) (ht : ∀ z ∈ e.target, eval z M.Q ≠ 0)
    {A : Set E} (ho : IsOpen A) (hp : A ⊆ principal P) (hμ : volume (A \ B.occupied e) = 0) :
    let W := e.source ∩ e ⁻¹' A
    W ⊆ M.attained P ∧ volume (B.affineProjection '' (W \ range M.affineMap)) = 0 := by
  intro W
  have H : volume (e '' (W \ range M.affineMap)) = 0 := by
    refine measure_mono_null ?_ hμ
    rintro _ ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨hx.2,M.source_missing e he ht hx.1 hn⟩
  refine ⟨?_,by rw [he]; exact H⟩
  intro a ha
  refine ⟨?_,?_⟩
  · by_contra hn
    let V := W ∩ (closure (range M.affineMap))ᶜ
    have hw : IsOpen W := e.isOpen_inter_preimage ho
    have hv : IsOpen V := hw.inter isClosed_closure.isOpen_compl
    have hpos := (e.isOpen_image_of_subset_source hv (fun _ h => h.1.1)).measure_ne_zero
      (μ := volume) (Nonempty.image _ ⟨a,ha,hn⟩)
    have hsub : V ⊆ W \ range M.affineMap := fun _ h => ⟨h.1,fun hm => h.2 (subset_closure hm)⟩
    exact hpos (measure_mono_null (image_mono hsub) H)
  · rw [he]
    exact hp ha.2

def Occupies (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ e : OpenPartialHomeomorph B.affine E, B.affineProjection = e →
    (∀ z ∈ e.target, eval z M.Q ≠ 0) →
    ∀ A : Set E, IsOpen A → IsPreconnected A → A ⊆ e.target →
    (∀ z ∈ A, eval z P ≠ 0) → (A ∩ B.occupied e).Nonempty → volume (A \ B.occupied e) = 0

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem local_attained {P : Pₙ} (hocc : M.Occupies P)
    (hbranch : ∀ a : B.affine, B.affineProjection a ∈ principal P →
      ∃ e : OpenPartialHomeomorph B.affine E, a ∈ e.source ∧ B.affineProjection = e ∧
        ∀ z ∈ e.target, eval z M.Q ≠ 0)
    (a : M.attained P) :
    ∃ W : Set B.affine, IsOpen W ∧ a.val ∈ W ∧ W ⊆ M.attained P ∧
      volume (B.affineProjection '' (W \ range M.affineMap)) = 0 := by
  obtain ⟨e,ha,he,ht⟩ := hbranch a a.property.2
  have hp : e a ∈ principal P := by rw [← he]; exact a.property.2
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (e.open_target.inter (principal_open P)) _
    ⟨e.map_source ha,hp⟩
  have hb := M.meets_occupied e he ha a.property.1 (ball_mem_nhds _ hr)
  have hh := hocc e he ht _ isOpen_ball (convex_ball _ _).isPreconnected
    (hs.trans inter_subset_left) (fun _ hz => (hs hz).2) hb
  exact ⟨_,e.isOpen_inter_preimage isOpen_ball,⟨ha,mem_ball_self hr⟩,
    M.full_chart e he ht isOpen_ball (hs.trans inter_subset_right) hh⟩

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem attained_open {P : Pₙ} (hocc : M.Occupies P)
    (hbranch : ∀ a : B.affine, B.affineProjection a ∈ principal P →
      ∃ e : OpenPartialHomeomorph B.affine E, a ∈ e.source ∧ B.affineProjection = e ∧
        ∀ z ∈ e.target, eval z M.Q ≠ 0) :
    IsOpen (M.attained P) ∧ volume (B.affineProjection '' (M.attained P \ range M.affineMap)) = 0 := by
  choose W ho hw hsub hnull using M.local_attained hocc hbranch
  refine ⟨isOpen_iff_mem_nhds.mpr fun a ha => mem_of_superset
    ((ho ⟨a,ha⟩).mem_nhds (hw ⟨a,ha⟩)) (hsub _),?_⟩
  rcases (M.attained P).eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  let _ : Nonempty (M.attained P) := ⟨⟨a,ha⟩⟩
  obtain ⟨t,ht⟩ := (HereditarilyLindelofSpace.isLindelof (M.attained P)).indexed_countable_subcover
    W ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw _⟩)
  refine measure_mono_null ?_ (measure_iUnion_null fun i => hnull (t i))
  rintro _ ⟨x,⟨hx,hm⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
  exact mem_iUnion.mpr ⟨i,x,⟨hi,hm⟩,rfl⟩

end Equations

end CheegerColding.GrowthFieldGenerators

end KahlerRigidity
