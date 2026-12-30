import KahlerRigidity.WeightedSpectral
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Compactness.Localization

/-!
# A local energy criterion for distributional solutions

A fixed compact cutoff converts an interior smooth resolvent into a
compact smooth test. Its energy is bounded by the norm of the original
energy element. We obtain the estimate by testing against smooth data
and then using density in the energy completion.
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

open UniformSpace

/-- Localize a smooth representative without any boundary hypothesis. -/
def compactProduct (χ : EnergyTest D Ω) (V : X → ℝ) (hΩ : IsOpen Ω)
    (hV : ContMDiffOn Iᵣ R ∞ V Ω) : EnergyTest D Ω :=
  ⟨fun x => χ x * V x, by
    have ht : tsupport (fun x => χ x * V x) ⊆ Ω :=
      tsupport_mul_subset_left.trans χ.support_subset
    refine ⟨?_,χ.hasCompactSupport.mul_right,ht⟩
    apply contMDiff_of_tsupport
    intro x hx
    exact (χ.smooth x).mul (hV.contMDiffAt (hΩ.mem_nhds (ht hx)))⟩

/-- The cutoff is fixed before choosing the smooth representative. -/
theorem compactProduct_bound [PreconnectedSpace X] (hΩ : IsOpen Ω) (χ : EnergyTest D Ω) :
    ∃ C ≥ 0, ∀ (v : H1Zero D Ω) (V : X → ℝ) (hV : ContMDiffOn Iᵣ R ∞ V Ω),
      V =ᵐ[g.volumeMeasure.restrict Ω] (toL2 D Ω v : X → ℝ) →
      ‖compactProduct χ V hΩ hV‖ ≤ C * ‖v‖ := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_mulSmooth_norm_bound (D := D) (Ω := Ω) χ χ.smooth χ.hasCompactSupport
  refine ⟨C,hC,fun v V hV he => ?_⟩
  let u := compactProduct χ V hΩ hV
  let A := fun x => χ x * (u x - D.laplacian u x)
  have hA : MemLp A 2 g.volumeMeasure :=
    (χ.smooth.continuous.mul (u.smooth.continuous.sub (D.continuous_laplacian u.smooth))).memLp_of_hasCompactSupport χ.hasCompactSupport.mul_right
  let a := hA.toLp A
  have htest (w : EnergyTest D Ω) :
      ⟪a,toL2 D Ω (w : H1Zero D Ω)⟫_ℝ = ⟪u,w.mulSmooth χ χ.smooth⟫_ℝ := by
    rw [toL2_coe,L2.inner_def,EnergyTest.inner_eq,energyInner_eq_integral_oneSubLaplacian]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp,w.memLp.coeFn_toLp] with x ha hw
    change inner ℝ (a x) ((testToL2 D Ω w) x) = _
    rw [real_inner_comm,Real.inner_apply,
      show a x = A x from ha,show (testToL2 D Ω w) x = w x from hw,
      EnergyTest.mulSmooth_apply]
    dsimp [A]
    ring
  have hh (w : H1Zero D Ω) :
      ⟪a,toL2 D Ω w⟫_ℝ ≤ ‖u‖ * (C * ‖w‖) := by
    induction w using Completion.induction_on with
    | hp =>
      exact isClosed_le
        (show Continuous (fun w => ⟪a,toL2 D Ω w⟫_ℝ) from
          continuous_const.inner (toL2 D Ω).continuous)
        (continuous_const.mul (continuous_const.mul continuous_norm))
    | ih w =>
      rw [htest,Completion.norm_coe]
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_left (hbound w) (norm_nonneg u))
  have hrep : ⟪a,toL2 D Ω v⟫_ℝ = ‖u‖^2 := by
    rw [L2.inner_def,EnergyTest.norm_sq,energyInner_eq_integral_oneSubLaplacian]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp,(ae_restrict_iff' hΩ.measurableSet).mp he] with x ha hx
    rw [Real.inner_apply,show a x = A x from ha]
    change χ x * (u x - D.laplacian u x) * _ =
      (u x - D.laplacian u x) * (χ x * V x)
    by_cases h : x ∈ Ω
    · rw [hx h]
      ring
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (χ.support_subset hm))
      simp [hz]
  have hle := hh v
  rw [hrep,pow_two] at hle
  by_cases h : ‖u‖ = 0
  · exact h.le.trans (by positivity)
  exact le_of_mul_le_mul_left hle (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h))

/-- A compactly supported distribution of the form `(1-Δ)u` which
is bounded in the test energy forces `u` into the energy completion. -/
theorem in_energy_of_test_bound [PreconnectedSpace X]
    (hn : 0 < m) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    {u : X → ℝ} (hu : MemLp u 2 g.volumeMeasure)
    (χ : EnergyTest D Ω)
    (hχ : ∀ x, u x ≠ 0 → (χ : X → ℝ) =ᶠ[𝓝 x] fun _ => 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ w : EnergyTest D Ω,
      (∫ x, u x * (w x - D.laplacian w x) ∂g.volumeMeasure)^2 ≤ M * ‖w‖^2) :
    ∃ v : H1Zero D Ω, (toL2 D Ω v : X → ℝ) =ᵐ[g.volumeMeasure] u := by
  have hs (x : X) (hx : x ∉ Ω) : u x = 0 := by
    by_contra he
    have h1 : χ x = 1 := (hχ x he).eq_of_nhds
    exact hx (χ.support_subset (subset_tsupport _ (show χ x ≠ 0 by rw [h1]; norm_num)))
  obtain ⟨C,hC,hbound⟩ := compactProduct_bound hΩ χ
  let u' := (hu.restrict (s := Ω)).toLp u
  have htest (f : Lp ℝ 2 (g.volumeMeasure.restrict Ω)) (hf : RegularData D Ω f) :
      ⟪u',f⟫_ℝ^2 ≤ M * C ^ 2 * ‖domainResolvent D Ω f‖^2 := by
    obtain ⟨V,hV,hev,hf'⟩ := hf
    let w := compactProduct χ V hΩ hV
    have he : ⟪u',f⟫_ℝ = ∫ x, u x * (w x - D.laplacian w x) ∂g.volumeMeasure := by
      rw [L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ω) (f := fun x => u x * (w x - D.laplacian w x)) (by
          intro x hx; rw [hs x hx,zero_mul])]
      apply integral_congr_ae
      filter_upwards [(hu.restrict (s := Ω)).coeFn_toLp,hf'] with x hx hx'
      rw [Real.inner_apply,show u' x = u x from hx]
      by_cases h : u x = 0
      · simp [h]
      have he : (w : X → ℝ) =ᶠ[𝓝 x] V := by
        filter_upwards [hχ x h] with y hy
        change χ y * V y = V y
        rw [hy,one_mul]
      change V x - D.laplacian V x = f x at hx'
      rw [D.laplacian_eq_of_eventuallyEq he,he.eq_of_nhds,hx']
    rw [he,mul_assoc M]
    refine (hb w).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) (hbound _ _ _ hev) 2
  obtain ⟨v,_,hv⟩ := in_energy_of_resolvent_bound hn hΩ hc u' (by positivity) htest
  have he : (toL2 D Ω v : X → ℝ) =ᵐ[g.volumeMeasure.restrict Ω] u :=
    (toDomainL2_ae v).symm.trans (by rw [hv]; exact (hu.restrict (s := Ω)).coeFn_toLp)
  refine ⟨v,?_⟩
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp he,
    toL2_ae_zero_outside hΩ.measurableSet v] with x hin hout
  by_cases hx : x ∈ Ω
  · exact hin hx
  exact (hout hx).trans (hs x hx).symm


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
