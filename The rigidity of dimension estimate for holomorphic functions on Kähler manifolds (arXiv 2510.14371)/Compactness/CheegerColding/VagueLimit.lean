import CheegerColding.CompactTests

/-!
# Local weak compactness of measures on a proper metric space

Integrate a common dense family on each compact ball. The limiting
values define a positive linear functional on all continuous compactly
supported functions. Riesz–Markov supplies a single regular measure.
Only bounds on bounded balls are required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open CompactlySupported CompactlySupportedContinuousMap
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Convergence against continuous compactly supported tests. -/
def VagueLimit (ν : ℕ → Measure Y) (μ : Measure Y) : Prop :=
  ∀ f : C_c(Y,ℝ), Tendsto (fun i => ∫ y, f y ∂ν i) atTop (𝓝 (∫ y, f y ∂μ))

theorem vagueLimit_of_test_limits [ProperSpace Y] (ν : ℕ → Measure Y)
    [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    (h : ∀ f : C_c(Y,ℝ), ∃ a : ℝ, Tendsto (fun i => ∫ y, f y ∂ν i) atTop (𝓝 a)) :
    ∃ μ : Measure Y, μ.Regular ∧ VagueLimit ν μ := by
  let A (i : ℕ) := integralPositiveLinearMap (ν i)
  choose a ha using h
  have ht (f : C_c(Y,ℝ)) : Tendsto (fun i => A i f) atTop (𝓝 (a f)) := ha f
  let Λ : C_c(Y,ℝ) →ₚ[ℝ] ℝ :=
    { toFun := a
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (ht (f+g))
        simpa only [map_add] using (ht f).add (ht g)
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (ht (c • f))
        simpa only [map_smul,RingHom.id_apply] using (ht f).const_smul c
      monotone' := by
        intro f g hfg
        exact le_of_tendsto_of_tendsto (ht f) (ht g)
          (Eventually.of_forall fun i => (A i).monotone hfg) }
  refine ⟨RealRMK.rieszMeasure Λ,inferInstance,fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  exact ha f

theorem vague_subsequence [ProperSpace Y] (o : Y) (ν : ℕ → Measure Y)
    [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ i, (ν i).real (closedBall o R) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y), StrictMono φ ∧ μ.Regular ∧ VagueLimit (ν ∘ φ) μ := by
  let K (j : ℕ) := closedBall o ((j : ℝ)+1)
  have hK (j : ℕ) : IsCompact (K j) := isCompact_closedBall _ _
  let _ : ∀ j, CompactSpace (K j) := fun j => isCompact_iff_compactSpace.mp (hK j)
  let ρ (i j : ℕ) := Measure.comap (Subtype.val : K j → Y) (ν i)
  have hmass (i j : ℕ) : ρ i j univ = ν i (K j) := by
    unfold ρ
    rw [comap_subtype_coe_apply (hK j).measurableSet, image_univ, Subtype.range_val]
  let _ : ∀ i j, IsFiniteMeasure (ρ i j) := fun i j =>
    ⟨by rw [hmass]; exact (hK j).measure_lt_top⟩
  have hbound (j : ℕ) : ∃ C : ℝ, ∀ i, (ρ i j).real univ ≤ C := by
    obtain ⟨C,hC⟩ := hb ((j : ℝ)+1) (by positivity)
    exact ⟨C,fun i => by rw [Measure.real,hmass]; exact hC i⟩
  obtain ⟨φ,hφ,ht⟩ := compact_test_subsequence ρ hbound
  have htest (f : C_c(Y,ℝ)) : ∃ a : ℝ,
      Tendsto (fun i => ∫ y, f y ∂(ν ∘ φ) i) atTop (𝓝 a) := by
    obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall o
    obtain ⟨j,hj⟩ := exists_nat_gt R
    have hsub : tsupport f ⊆ K j := hR.trans (closedBall_subset_closedBall (by linarith))
    let g : C(K j,ℝ) := ⟨fun y => f y.val, f.continuous.comp continuous_subtype_val⟩
    obtain ⟨a,ha⟩ := ht j g
    refine ⟨a,ha.congr' (Eventually.of_forall fun i => ?_)⟩
    change (∫ y : K j, f y.val ∂Measure.comap Subtype.val (ν (φ i))) = _
    rw [integral_subtype_comap (hK j).measurableSet]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact by_contra fun hne => hx (hsub (subset_closure (show x ∈ Function.support f from hne)))
  let _ : ∀ i, IsFiniteMeasureOnCompacts ((ν ∘ φ) i) := fun i =>
    inferInstanceAs (IsFiniteMeasureOnCompacts (ν (φ i)))
  obtain ⟨μ,hμ,hlim⟩ := vagueLimit_of_test_limits (ν ∘ φ) htest
  exact ⟨φ,μ,hφ,hμ,hlim⟩

end CheegerColding
