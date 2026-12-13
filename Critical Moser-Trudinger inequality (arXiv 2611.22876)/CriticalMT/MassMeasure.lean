import CriticalMT.MassLimit
import CriticalMT.MassTests

/-!
# Monge–Ampère measures for finite-mass approximations

We take weak limits on the compact closure. The intrinsic integrals
against negative continuous PSH tests identify every cluster point.
A continuous negative exhaustion then rules out loss at the boundary.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction
open KEBall KEBall.BedfordTaylor KEBall.Cegrell PshLines
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.FiniteMass
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R M : ℝ}
  {v : ComplexModel n → EReal} {w f : ComplexModel n → ℝ}

abbrev carrier (Ω : Opens (ComplexModel n)) := closure (Ω : Set (ComplexModel n))

theorem compact (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R) : IsCompact (carrier Ω) :=
  (isCompact_closedBall (0 : ComplexModel n) R).of_isClosed_subset isClosed_closure
    (closure_minimal (hΩ.trans ball_subset_closedBall) isClosed_closedBall)

def onClosure (hw : IsE0 Ω w) : FiniteMeasure (carrier Ω) :=
  ⟨(topMeasure hw.locallyBoundedPsh).comap Subtype.val,
    ⟨(Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet).trans_lt
      ((measure_mono (subset_univ _)).trans_lt hw.finiteMass)⟩⟩

theorem push_onClosure (hw : IsE0 Ω w) :
    ((onClosure hw : Measure (carrier Ω)).map Subtype.val) = topMeasure hw.locallyBoundedPsh := by
  change ((topMeasure hw.locallyBoundedPsh).comap (Subtype.val : carrier Ω → _)).map Subtype.val = _
  rw [map_comap_subtype_coe isClosed_closure.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem ((carried hw).mono fun _ hx => subset_closure hx)

theorem integral_onClosure (hw : IsE0 Ω w) (f : ComplexModel n → ℝ) :
    (∫ x : carrier Ω, f x ∂(onClosure hw : Measure (carrier Ω))) =
      ∫ x, f x ∂topMeasure hw.locallyBoundedPsh := by
  rw [← push_onClosure hw,
    (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).integral_map]

def measures (p : MassApproximation Ω v M) (j : ℕ) := onClosure (p.mem j)

theorem measures_le (p : MassApproximation Ω v M) (j : ℕ) :
    (measures p j).mass ≤ (ENNReal.ofReal (M / (2 * Real.pi)^n)).toNNReal := by
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  have he := congrArg (fun μ : Measure (ComplexModel n) => μ univ) (push_onClosure (p.mem j))
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at he
  exact he.trans_le (p.mass j)

def Represents (Ω : Opens (ComplexModel n)) (v : ComplexModel n → EReal)
    (μ : FiniteMeasure (carrier Ω)) : Prop :=
  ∀ f : ComplexModel n → ℝ, Test Ω f → (∀ x ∈ carrier Ω, f x ≤ 0) →
    -(∫ x : carrier Ω, f x ∂(μ : Measure (carrier Ω))) = (total Ω v f).toReal

theorem cluster_represents (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : MassApproximation Ω v M) {μ : FiniteMeasure (carrier Ω)}
    (hc : MapClusterPt μ atTop (measures p)) : Represents Ω v μ := by
  let : CompactSpace (carrier Ω) := isCompact_iff_compactSpace.mp (compact hΩ)
  intro f hf hneg
  let φ : C(carrier Ω,ℝ) := ⟨fun x => f x,hf.cont.comp continuous_subtype_val⟩
  let F (ν : FiniteMeasure (carrier Ω)) :=
    ENNReal.ofReal (-(∫ x, φ x ∂(ν : Measure (carrier Ω))))
  have ht : Tendsto F (𝓝 μ) (𝓝 (F μ)) :=
    ENNReal.tendsto_ofReal ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id (α := FiniteMeasure (carrier Ω)) (x := 𝓝 μ))) (BoundedContinuousFunction.mkOfCompact φ)).neg
  have hp : Tendsto F (map (measures p) atTop) (𝓝 (total Ω v f)) := by
    rw [tendsto_map'_iff]
    apply (tendsto_wt hn hΩ hf.cont hf.psh (fun x hx => hneg x (subset_closure hx)) p).congr
    intro j
    unfold F
    dsimp only [Function.comp_apply,measures,φ,ContinuousMap.coe_mk]
    rw [integral_onClosure]
    rfl
  let : NeBot (𝓝 μ ⊓ map (measures p) atTop) := hc
  have he : F μ = total Ω v f := tendsto_nhds_unique
    (ht.mono_left (inf_le_left (b := map (measures p) atTop))) (hp.mono_left inf_le_right)
  have hle : (∫ x : carrier Ω, f x ∂(μ : Measure (carrier Ω))) ≤ 0 :=
    integral_nonpos fun x => hneg x x.property
  rw [← he]
  exact (ENNReal.toReal_ofReal (neg_nonneg.mpr hle)).symm

theorem unique (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    {μ ν : FiniteMeasure (carrier Ω)} (hm : Represents Ω v μ) (hn : Represents Ω v ν) : μ = ν := by
  let : CompactSpace (carrier Ω) := isCompact_iff_compactSpace.mp (compact hΩ)
  apply ext_tests (Ω := Ω)
  intro f hf
  obtain ⟨D,hD⟩ := (compact hΩ).exists_bound_of_continuousOn hf.cont.continuousOn
  let c := max 0 D
  have he (g) (hg : Test Ω g) (hle : ∀ x ∈ carrier Ω, g x ≤ 0) :=
    neg_injective ((hm g hg hle).trans (hn g hg hle).symm)
  have he₁ := he _ (Test.const Ω (-c)) (fun _ _ => neg_nonpos.mpr (le_max_left _ _))
  have he₂ := he _ (hf.add (Test.const Ω (-c))) (fun x hx =>
    by
    rw [← sub_eq_add_neg,sub_nonpos]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact (hD x hx).trans (le_max_right _ _))
  have hi (ρ : FiniteMeasure (carrier Ω)) :
      Integrable (fun x : carrier Ω => f x) (ρ : Measure (carrier Ω)) :=
    (hf.cont.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x : carrier Ω, f x + -c ∂(μ : Measure (carrier Ω))) =
    ∫ x : carrier Ω, f x + -c ∂(ν : Measure (carrier Ω)) at he₂
  rw [integral_add (hi μ) (integrable_const _), integral_add (hi ν) (integrable_const _), he₁] at he₂
  exact add_right_cancel he₂

theorem exists_represents (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : MassApproximation Ω v M) : ∃ μ, Represents Ω v μ := by
  let : CompactSpace (carrier Ω) := isCompact_iff_compactSpace.mp (compact hΩ)
  obtain ⟨μ,_,hc⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (carrier Ω) (ENNReal.ofReal (M / (2 * Real.pi)^n)).toNNReal).exists_mapClusterPt
    (u := measures p) (f := atTop) (le_principal_iff.mpr
      (eventually_map.mpr (Eventually.of_forall (measures_le p))))
  exact ⟨μ,cluster_represents hn hΩ p hc⟩

theorem tendsto_measures (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : MassApproximation Ω v M) {μ : FiniteMeasure (carrier Ω)} (hm : Represents Ω v μ) :
    Tendsto (measures p) atTop (𝓝 μ) := by
  let : CompactSpace (carrier Ω) := isCompact_iff_compactSpace.mp (compact hΩ)
  apply (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (carrier Ω) (ENNReal.ofReal (M / (2 * Real.pi)^n)).toNNReal).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (measures_le p))
  exact fun _ _ hc => unique hΩ (cluster_represents hn hΩ p hc) hm

theorem total_mass (hn : 0 < n) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (p : MassApproximation Ω v M) {μ : FiniteMeasure (carrier Ω)} (hm : Represents Ω v μ) :
    (μ : Measure (carrier Ω)) univ = mass Ω v := by
  have he := hm _ (Test.const Ω (-1)) (by intros; norm_num)
  rw [integral_const, smul_eq_mul, mul_neg_one, neg_neg] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    ((mass_bound hn hΩ p).trans_lt ENNReal.ofReal_lt_top).ne).mp he

end CriticalMT.FiniteMass
