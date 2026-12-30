import KahlerRigidity.DomainClosed

/-!
# The Cauchy–Riemann equations for a smooth interior representative
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


variable {φ β θ a b c d : X → ℝ}


variable [ProperSpace X] [PreconnectedSpace X]

theorem DomainSolution.dbar_zero (hm : 0 < m) {f : X → ℂ} (h : DomainSolution K Ω θ β f)
    (ho : IsOpen Ω) (hθ : ContMDiffOn Iᵣ R ∞ θ Ω) (hβ : ContMDiffOn Iᵣ R ∞ β Ω)
    (hcut : BoundaryCutoffs D Ω β) {U : Set X} (hU : IsOpen U) (hs : U ⊆ Ω)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ea : a =ᵐ[g.volumeMeasure.restrict U] fun z => (f z).re)
    (eb : b =ᵐ[g.volumeMeasure.restrict U] fun z => (f z).im)
    {x : X} (hx : x ∈ U) : dbar K a b x = 0 := by
  let V := dbar K a b
  have hV := dbar_smooth K ha hb
  obtain ⟨χ,hχ,cχ,sχ,hn,hone,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) isCompact_singleton hU (singleton_subset_iff.mpr hx)
  have hχx : χ x = 1 := (hone.filter_mono (nhds_le_nhdsSet (mem_singleton x))).self_of_nhds
  let Z : TM := fun y => χ y • V y
  have hZ : ContMDiff Iᵣ IT ∞ (T% Z) := fun z => (hχ z).smul_section (hV z)
  have sZ : tsupport Z ⊆ U := by
    apply Subset.trans _ sχ
    refine closure_minimal ?_ (isClosed_tsupport _)
    exact fun z hz => subset_tsupport χ fun he => hz (by simp [Z,he])
  have cZ : HasCompactSupport Z := by
    refine HasCompactSupport.of_support_subset_isCompact cχ.isCompact fun z hz => ?_
    exact subset_tsupport χ fun he => hz (by simp [Z,he])
  have hz : pairing K (fun _ => 0) Z a b = 0 := by
    refine Eq.trans (pairing_local K _ hZ ?_) (h.closed K hm ho hθ hβ hcut hZ cZ (sZ.trans hs))
    filter_upwards [ae_imp_of_ae_restrict ea,ae_imp_of_ae_restrict eb] with z ha' hb' hz
    exact ⟨ha' (sZ hz),hb' (sZ hz)⟩
  rw [pairing_form K contMDiff_const ha hb hZ cZ,form] at hz
  simp only [neg_zero,Real.exp_zero,mul_one,Z,map_smul,smul_eq_mul] at hz
  have hh : ContMDiff Iᵣ R ∞ (fun y => g.inner y (V y) (V y)) := fun y =>
    (inner_reg g (Eventually.of_forall hV) (Eventually.of_forall hV) (x := y)).self_of_nhds
  let : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  by_contra hv
  have hp : 0 < (∫ y, χ y * g.inner y (V y) (V y) ∂g.volumeMeasure) :=
    (hχ.continuous.mul hh.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := x) cχ.mul_right (fun y => mul_nonneg (hn y).1 (inner_nonneg g y (V y)))
        (by simpa only [hχx,one_mul] using (g.pos x _ hv).ne')
  exact hp.ne hz.symm

open private part from KahlerRigidity.UniformWeight

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] [ProperSpace X] in
theorem complex_linear_of_dbar_zero_at {u : X → ℂ} (hu : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u)
    {x : X} (h : dbar K (fun y => (u y).re) (fun y => (u y).im) x = 0)
    (w : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ u x (K.J x w) = Complex.I * mvfderiv Iᵣ u x w := by
  have he (v : TangentSpace Iᵣ x) :
      mvfderiv Iᵣ (Complex.reCLM ∘ u) x (K.J x v) =
        -mvfderiv Iᵣ (Complex.imCLM ∘ u) x v := by
    have hv := congrArg (fun y => g.inner x y (K.J x v)) h
    simp only [dbar,map_add,add_apply,K.isometry,D.inner_gradient,map_zero,zero_apply] at hv
    exact eq_neg_of_add_eq_zero_left hv
  apply Complex.ext
  · simpa only [part (hu x),Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_re] using he w
  · have hi := he (K.J x w)
    rw [K.sq,map_neg] at hi
    simpa only [part (hu x),Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_im] using
      neg_injective hi.symm

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
