import KahlerRigidity.VectorCoordinates

/-!
# A measurable orthonormal frame

Select the first chart in a countable cover on which the extended frame is
orthonormal. Norms and inner products are independent of this selection.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


structure MeasurableFrame (g : RiemannianMetric m X) where
  field : Fin m → TM
  ortho : ∀ x, OrthoAt g field Finset.univ x
  meas : ∀ U : TM, ContMDiff Iᵣ IT ∞ (T% U) →
    Measurable (fun x => coords g field x (U x))

theorem exists_measurableFrame (g : RiemannianMetric m X)
    [SecondCountableTopology X] [Nonempty X] : Nonempty (MeasurableFrame g) := by
  classical
  choose U hU using local_frame g
  choose S hsub ho hx using fun x => _root_.mem_nhds_iff.mp (hU x)
  obtain ⟨J,hJ,hcov⟩ := isLindelof_univ.elim_countable_subcover S ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have hne : J.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    exact ⟨i,hi⟩
  obtain ⟨p,hp⟩ := hJ.exists_eq_range hne
  have h : ∀ x, ∃ i : ℕ, x ∈ S (p i) := by
    intro x
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    rw [hp] at hj
    obtain ⟨i,rfl⟩ := hj
    exact ⟨i,hx⟩
  let l := fun x => Nat.find (h x)
  have hl : Measurable l :=
    measurable_find h (fun i => (ho (p i)).measurableSet)
  have hm : ∀ x, x ∈ S (p (l x)) := fun x => Nat.find_spec (h x)
  let B := fun i x => U (p (l x)) i x
  refine ⟨B,fun x => (hsub _ (hm x)).1,fun V hV => ?_⟩
  apply measurable_of_isOpen
  intro t ht
  have he : (fun x => coords g B x (V x)) ⁻¹' t =
      ⋃ i, (l ⁻¹' {i}) ∩ (S (p i) ∩ (fun x => coords g (U (p i)) x (V x)) ⁻¹' t) := by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨l x,rfl,hm x,h⟩
    · intro h
      obtain ⟨i,he,_,hi⟩ := mem_iUnion.mp h
      change l x = i at he
      subst i
      exact hi
  rw [he]
  refine MeasurableSet.iUnion fun i => (hl (measurableSet_singleton _)).inter ?_
  have hs := coords_continuous g (U := U (p i)) (ho (p i))
    (fun y hy => (hsub (p i) hy).2) hV
  exact (hs.isOpen_inter_preimage (ho _) ht).measurableSet

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
