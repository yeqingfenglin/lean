import KahlerRigidity.WeightedInterior
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff

/-!
# Smooth representatives of locally finite energy harmonic functions

A localization equals the original function near the chosen point. Local
representatives agree on every overlap by positivity of volume. A countable
subcover then suffices to prove almost everywhere equality globally, even
when the original function does not have finite unweighted norm.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

variable [PreconnectedSpace X] [SecondCountableTopology X]

theorem harmonic_representative_near [LocallyCompactSpace X]
    (hm : 0 < m) {u : X → ℝ} (he : LocalEnergy D u) (hu : WeakHarmonic D u) (x : X) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ U : X → ℝ,
      ContMDiffOn Iᵣ R ∞ U W ∧ U =ᵐ[g.volumeMeasure.restrict W] u := by
  obtain ⟨S,hc,hS⟩ := exists_compact_mem_nhds x
  let Ω := interior S
  have hx : x ∈ Ω := mem_interior_iff_mem_nhds.mpr hS
  have hΩ : IsCompact (closure Ω) :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hc.isClosed)
  obtain ⟨ζ,hζ,cζ,sζ,_,h1,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) (isCompact_singleton (x := x)) isOpen_interior (singleton_subset_iff.mpr hx)
  let χ : EnergyTest D Ω := ⟨ζ,hζ,cζ,sζ⟩
  obtain ⟨v,hv⟩ := he Ω isOpen_interior hΩ χ
  have hx1 : ζ =ᶠ[𝓝 x] fun _ => 1 := h1.filter_mono (nhds_le_nhdsSet (mem_singleton x))
  obtain ⟨W,hW,hWo,hxW⟩ := mem_nhds_iff.mp (inter_mem (isOpen_interior.mem_nhds hx) hx1)
  refine ⟨W,hWo,hxW,interior_harmonic_representative hm hWo
    (hW.trans inter_subset_left) v (fun a ha ca _ => hu a ha ca) ?_⟩
  filter_upwards [hv.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem hWo.measurableSet] with y hy hyW
  rw [hy,show χ y = 1 from (hW hyW).2,one_mul]

theorem smooth_harmonic_representative [LocallyCompactSpace X]
    (hm : 0 < m) {u : X → ℝ} (he : LocalEnergy D u) (hu : WeakHarmonic D u) :
    ∃ U : X → ℝ, ContMDiff Iᵣ R ∞ U ∧ U =ᵐ[g.volumeMeasure] u := by
  let : g.volumeMeasure.IsOpenPosMeasure := volumeMeasure_isOpenPosMeasure
  choose V hV hxV F hs hae using harmonic_representative_near hm he hu
  let U : X → ℝ := fun x => F x x
  have heq (i : X) : EqOn U (F i) (V i) := by
    intro x hx
    have h : EqOn (F x) (F i) (V x ∩ V i) :=
      Measure.eqOn_open_of_ae_eq (μ := g.volumeMeasure)
        (Filter.EventuallyEq.trans
          (ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae x))
          (Filter.EventuallyEq.symm
            (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae i))))
        ((hV x).inter (hV i))
        ((hs x).continuousOn.mono inter_subset_left)
        ((hs i).continuousOn.mono inter_subset_right)
    exact h ⟨hxV x,hx⟩
  refine ⟨U, fun x => ?_, ?_⟩
  · exact ((hs x).contMDiffAt ((hV x).mem_nhds (hxV x))).congr_of_eventuallyEq
      (eventuallyEq_iff_exists_mem.mpr ⟨V x,(hV x).mem_nhds (hxV x),heq x⟩)
  obtain ⟨J,hJ,hc⟩ := isLindelof_univ.elim_countable_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x,hxV x⟩)
  let : Countable J := hJ.to_subtype
  have hall : ∀ᵐ x ∂g.volumeMeasure, ∀ i : J, x ∈ V i.val → F i.val x = u x :=
    ae_all_iff.mpr fun i => ae_imp_of_ae_restrict (hae i.val)
  filter_upwards [hall] with x hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hc (mem_univ x))
  exact (heq i hxi).trans (hx ⟨i,hi⟩ hxi)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
