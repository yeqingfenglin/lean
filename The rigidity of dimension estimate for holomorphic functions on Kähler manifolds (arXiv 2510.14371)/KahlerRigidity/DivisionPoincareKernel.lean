import KahlerRigidity.WeightedInterior
import PoincareLib.Geometry.Riemannian.Heat.Energy.VolumeSupport
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.Minimization
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Support
import PoincareLib.Geometry.Riemannian.Metric.Gradient.LevelDistance

/-!
# Triviality of the zero-boundary energy kernel

On a precompact open set, extend an element of zero gradient energy by
zero to the whole manifold. Its global distributional Laplacian vanishes.
The smooth representative has compact support, hence is zero.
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


theorem energy_cauchy (u v : H1Zero D Ω) :
    (gradientEnergy D Ω u v)^2 ≤ gradientEnergy D Ω u u * gradientEnergy D Ω v v := by
  have h (t : ℝ) : 0 ≤ gradientEnergy D Ω u u * (t*t) +
      2 * gradientEnergy D Ω u v * t + gradientEnergy D Ω v v := by
    have h' := gradientEnergy_self_nonneg (t • u + v)
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,gradientEnergy_symm v u] at h'
    linarith only [h']
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

variable [ConnectedSpace X] [NoncompactSpace X]

theorem zero_of_compact_harmonic (hc : MetricComplete g)
    {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (cu : HasCompactSupport u)
    (h : UniformWeight.WeakHarmonic D u) : u = 0 := by
  let : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let q : EnergyTest D univ := ⟨u,hu,cu,subset_univ _⟩
  have he : (∫ z, g.inner z (D.gradient u z) (D.gradient u z) ∂g.volumeMeasure) = 0 := by
    change (∫ z, g.inner z (D.gradient q z) (D.gradient q z) ∂g.volumeMeasure) = 0
    rw [← gradientEnergy_coe, gradientEnergy_eq_neg_inner_laplacianLp,toL2_coe,
      testToL2_inner_laplacianLp,h q q.smooth q.hasCompactSupport,neg_zero]
  have hn (z : X) : 0 ≤ g.inner z (D.gradient u z) (D.gradient u z) := by
    by_cases hz : D.gradient u z = 0
    · simp [hz]
    exact (g.pos z _ hz).le
  have hz : (fun z => g.inner z (D.gradient u z) (D.gradient u z)) = 0 := by
    refine g.volumeMeasure.eq_of_ae_eq ?_ (D.continuous_inner_gradient hu hu) continuous_const
    exact (integral_eq_zero_iff_of_nonneg hn (q.integrable_gradient q)).mp he
  have hne : tsupport u ≠ univ := fun h' =>
    NoncompactSpace.noncompact_univ (X := X) (by rw [← h']; exact cu.isCompact)
  obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr hne
  funext x
  have hsub := g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall hc hu x p
    (L := 0) (fun z _ => by
      change Real.sqrt (g.inner z (D.gradient u z) (D.gradient u z)) ≤ (0 : ℝ)
      rw [show g.inner z (D.gradient u z) (D.gradient u z) = 0 from congrFun hz z]
      simp)
  simpa [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport u from hp)] using hsub

theorem energy_kernel (hm : 0 < m) (hc : MetricComplete g)
    (ho : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) {u : H1Zero D Ω}
    (hu : gradientEnergy D Ω u u = 0) : u = 0 := by
  let : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  let w := inclusion (subset_univ Ω) u
  have hzero : gradientEnergy D univ w w = 0 := by
    unfold w
    rw [gradientEnergy_inclusion,hu]
  have hweak : UniformWeight.WeakHarmonic D (toL2 D univ w) := by
    intro a ha ca
    let q : EnergyTest D univ := ⟨a,ha,ca,subset_univ _⟩
    have h := energy_cauchy w (q : H1Zero D univ)
    rw [hzero,zero_mul,gradientEnergy_eq_neg_inner_laplacianLp,
      inner_laplacianLp_eq_integral,neg_sq] at h
    exact eq_zero_of_pow_eq_zero (h.antisymm (sq_nonneg _))
  obtain ⟨U,hU,eU⟩ := UniformWeight.interior_harmonic_representative hm isOpen_univ
    (Subset.refl _) w (fun a ha ca _ => hweak a ha ca) Filter.EventuallyEq.rfl
  rw [Measure.restrict_univ] at eU
  rw [contMDiffOn_univ] at hU
  have e : U =ᵐ[g.volumeMeasure] (toL2 D Ω u : X → ℝ) := by
    simpa only [w,toL2_inclusion] using eU
  have hout : U =ᵐ[g.volumeMeasure.restrict (closure Ω)ᶜ] (fun _ => 0) := by
    apply (ae_restrict_iff' isClosed_closure.measurableSet.compl).mpr
    filter_upwards [e,toL2_ae_zero_outside ho.measurableSet u] with x hx hx' hz
    exact hx.trans (hx' (fun hx => hz (subset_closure hx)))
  have cU : HasCompactSupport U := by
    have he := Measure.eqOn_open_of_ae_eq hout isClosed_closure.isOpen_compl
      hU.continuous.continuousOn continuousOn_const
    exact HasCompactSupport.of_support_subset_isCompact hcΩ fun z hz =>
      by_contradiction fun hn => hz (he hn)
  have hz : U = 0 := zero_of_compact_harmonic hc hU cU (D := D) (by
    intro a ha ca
    rw [← hweak a ha ca]
    apply integral_congr_ae
    filter_upwards [eU] with x hx
    rw [hx])
  have hL : toL2 D Ω u = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (hz ▸ e.symm)
  rw [gradientEnergy_apply,hL,inner_zero_right,sub_zero,inner_self_eq_zero] at hu
  exact hu

end KahlerRigidity.Liu.ParallelComplexStructure.Division
