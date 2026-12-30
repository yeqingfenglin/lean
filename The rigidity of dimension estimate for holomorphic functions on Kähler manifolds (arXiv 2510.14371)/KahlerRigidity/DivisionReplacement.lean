import KahlerRigidity.DivisionMaximum
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.SmoothReplacement

/-!
# The harmonic comparison between two subharmonic functions

We use the variational Dirichlet solution, so only interior regularity
is needed. No smoothness of the distance sphere is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 940000

open PoincareMT PoincareMT.LeviCivitaData.Dirichlet UniformSpace
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)


lemma forcing_pair (q : EnergyTest D univ) (t : EnergyTest D Ω) :
    ⟪q.laplacianLp,testToL2 D Ω t⟫_ℝ =
      ∫ z, t z * D.laplacian q z ∂g.volumeMeasure := by
  rw [real_inner_comm,testToL2_inner_laplacianLp]

lemma forcing_integrable (q : EnergyTest D univ) (t : EnergyTest D Ω) :
    Integrable (fun z => t z * D.laplacian q z) g.volumeMeasure := by
  apply (integrable_l2_mul_laplacian (testToL2 D Ω t) q).congr
  filter_upwards [t.memLp.coeFn_toLp] with z hz
  rw [show testToL2 D Ω t z = t z from hz]

lemma continuous_le_on {u v : X → ℝ} (ho : IsOpen Ω)
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (h : ∀ᵐ x ∂g.volumeMeasure.restrict Ω, u x ≤ v x) : ∀ x ∈ Ω, u x ≤ v x := by
  let : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  have he : (fun z => max (u z) (v z)) =ᵐ[g.volumeMeasure.restrict Ω] v :=
    h.mono fun z hz => max_eq_right hz
  exact fun x hx => max_eq_right_iff.mp (Measure.eqOn_open_of_ae_eq he ho (hu.sup hv) hv hx)

variable [ConnectedSpace X]

theorem test_comparison (hm : 0 < m) (ho : IsOpen Ω)
    {P M : ℝ} (hP₀ : 0 ≤ P) (hP : HasTestPoincare D Ω P)
    (q b : EnergyTest D univ) (hq : ∀ z ∈ Ω, 0 ≤ D.laplacian q z)
    (hb : ∀ z ∈ Ω, D.laplacian q z ≤ D.laplacian b z) (hM : ∀ z, b z ≤ M) :
    ∃ u : X → ℝ, ContMDiffOn Iᵣ R ∞ u Ω ∧ (∀ z ∈ Ω, D.laplacian u z = 0) ∧
      (∀ z ∈ Ω, q z ≤ u z) ∧ (∀ z ∈ Ω, u z + (b z - q z) ≤ M) := by
  let w := weakPoisson D Ω hP₀ hP q.laplacianLp
  obtain ⟨u,hu,he,hl⟩ := exists_smooth_weakPoisson_replacement hm ho
    (subset_univ Ω) hP₀ hP q
  have he' : u =ᵐ[g.volumeMeasure.restrict Ω] fun z => q z + toL2 D Ω w z := by
    filter_upwards [he,ae_restrict_of_ae (Lp.coeFn_add (testToL2 D univ q) (toL2 D Ω w)),
      ae_restrict_of_ae q.memLp.coeFn_toLp] with z hz hz' hz''
    exact hz.trans (hz'.trans (congrArg (· + toL2 D Ω w z) hz''))
  have hw (t : EnergyTest D Ω) :
      gradientEnergy D Ω w (t : H1Zero D Ω) =
        ∫ z, t z * D.laplacian q z ∂g.volumeMeasure := by
    unfold w
    rw [weakPoisson_spec,toL2_coe,forcing_pair]
  have hlo : ∀ᵐ z ∂g.volumeMeasure, 0 ≤ toL2 D Ω w z := by
    have hmax := weak_maximum hP₀ hP (0 : EnergyTest D univ)
      (M := 0) (fun _ => le_rfl) (-w) (by
        intro t ht
        rw [map_neg,neg_apply,hw,forcing_pair]
        have hn : 0 ≤ ∫ z, t z * D.laplacian q z ∂g.volumeMeasure := by
          apply integral_nonneg
          intro z
          change 0 ≤ t z * D.laplacian q z
          by_cases hz : z ∈ Ω
          · exact mul_nonneg (ht _) (hq z hz)
          · rw [show t z = 0 from image_eq_zero_of_notMem_tsupport
              (fun h => hz (t.support_subset h)),zero_mul]
        have he0 (z : X) : D.laplacian (0 : EnergyTest D univ) z = 0 := by
          change D.laplacian (fun _ => 0) z = 0
          simpa using D.laplacian_const_mul 0 (fun _ => 1) z
        simpa only [he0,mul_zero,integral_zero] using neg_nonpos.mpr hn)
    rw [map_neg] at hmax
    filter_upwards [hmax,Lp.coeFn_neg (toL2 D Ω w)] with z hz hz'
    change (0 : ℝ) + _ ≤ 0 at hz
    simpa only [hz',Pi.neg_apply,zero_add,neg_nonpos] using hz
  have hup : ∀ᵐ z ∂g.volumeMeasure, b z + toL2 D Ω w z ≤ M := by
    refine weak_maximum hP₀ hP b hM w fun t ht => ?_
    rw [hw,forcing_pair]
    apply integral_mono (forcing_integrable q t) (forcing_integrable b t)
    intro z
    change t z * D.laplacian q z ≤ t z * D.laplacian b z
    by_cases hz : z ∈ Ω
    · exact mul_le_mul_of_nonneg_left (hb _ hz) (ht _)
    · rw [show t z = 0 from image_eq_zero_of_notMem_tsupport
        (fun h => hz (t.support_subset h)),zero_mul,zero_mul]
  refine ⟨u,hu,hl,continuous_le_on (g := g) ho q.smooth.continuous.continuousOn hu.continuousOn ?_,
    continuous_le_on (g := g) ho (hu.continuousOn.add
      (b.smooth.continuous.continuousOn.sub q.smooth.continuous.continuousOn)) continuousOn_const ?_⟩
  · filter_upwards [he',ae_restrict_of_ae hlo] with z h hz
    rw [h]
    exact le_add_of_nonneg_right hz
  · filter_upwards [he',ae_restrict_of_ae hup] with z h hz
    rw [h]
    linarith

end KahlerRigidity.Liu.ParallelComplexStructure.Division
