import KahlerRigidity.RichbergBranch

/-!
# Global Richberg approximation from local strict approximation
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
namespace KahlerRigidity.Richberg

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

open Metric

variable (K : ParallelComplexStructure D)

theorem smooth_strict [ProperSpace X] {V : X → ℝ} (h : K.LocalSmoothable V) :
    ∃ Φ : X → ℝ, ContMDiff Iᵣ R ∞ Φ ∧
      (∀ x, Φ x ∈ Icc (V x) (V x + 1)) ∧
      ∀ x v, v ≠ 0 → 0 < K.planeTrace Φ x v := by
  choose W ho hw ε hε ha using h
  choose ρ hρ hr using fun x => Metric.isOpen_iff.mp (ho x) x (hw x)
  obtain ⟨ι,c,r,t,ht,hfin,hcov⟩ := exists_locallyFinite_iUnion_eq_ball_radius_lt hρ
  let U := fun i => ball (c i) (t i)
  have hu (i : ι) : U i ⊆ W (c i) :=
    (ball_subset_ball (ht i).2.2.le).trans (hr (c i))
  choose χ hs _ hsub hχ h1 _ using fun i => Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) (isCompact_closedBall (c i) (r i)) isOpen_ball
    (closedBall_subset_ball (ht i).2.1)
  have hc (i : ι) : IsCompact (closure (U i)) :=
    (isCompact_closedBall (c i) (t i)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  choose a f hpos hf hb using fun i =>
    make_branch K (ho (c i)) (hε (c i)) (ha (c i)) (hu i) (hc i) (hs i) (hχ i)
  have hactive (x : X) : ∃ i, x ∈ tsupport (χ i) ∧ 1 < a i * (f i x - V x) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x : x ∈ ⋃ i, ball (c i) (r i))
    have he : χ i x = 1 :=
      ((h1 i).filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hi))).self_of_nhds
    have hx : x ∈ tsupport (χ i) := by
      by_contra hn
      exact zero_ne_one ((image_eq_zero_of_notMem_tsupport hn).symm.trans he)
    exact ⟨i,hx,(hb i x (hsub i hx)).2.2.1 he⟩
  let A : Patches V ι :=
    { support := fun i => tsupport (χ i)
      domain := U
      scale := a
      branch := f
      locallyFinite := hfin.subset hsub
      closed := fun i => isClosed_tsupport _
      inside := hsub
      isOpen := fun _ => isOpen_ball
      positive := hpos
      bounded := fun i x hx => (hb i x hx).1
      inactive := fun i x hx hn => (hb i x hx).2.1 (image_eq_zero_of_notMem_tsupport hn)
      covers := hactive }
  exact ⟨A.glue,A.smooth hf,A.bounds,A.strict K hf (fun i x hx => (hb i x hx).2.2.2)⟩

end KahlerRigidity.Richberg
