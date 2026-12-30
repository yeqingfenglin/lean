import KahlerRigidity.DomainSmooth

/-!
# Scalar regularity from first-order tests

When the distributional Cauchy–Riemann equation holds against all
compact vector tests, interior regularity needs neither a boundary
weight nor an exhaustion by cutoffs of small gradient.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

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
set_option quotPrecheck false
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {a b : X → ℝ} {f : X → ℂ}

/-- A scalar distribution annihilated by the adjoint on every compact
vector test in the open set. -/
def ClosedOn (Ω : Set X) (f : X → ℂ) : Prop :=
  ∀ Z : TM, ContMDiff Iᵣ IT ∞ (T% Z) → HasCompactSupport Z → tsupport Z ⊆ Ω →
    pairing K (fun _ => 0) Z (fun x => (f x).re) (fun x => (f x).im) = 0

theorem ClosedOn.equation (h : ClosedOn K Ω f) :
    WeakEquationOn K Ω (fun _ => 0) f := by
  intro a b ha hb ca cb sa sb
  refine Eq.trans ?_ (h _ (dbar_smooth K ha hb) (dbar_support K ca cb)
    (support_dbar_test K (⟨a,ha,ca,sa⟩ : EnergyTest D Ω) ⟨b,hb,cb,sb⟩))
  apply integral_congr_ae
  filter_upwards with x
  unfold rotate
  simp [Complex.inner,weightedLaplacian]
  ring

variable [ProperSpace X] [PreconnectedSpace X]

omit [ProperSpace X] [PreconnectedSpace X] in
theorem ClosedOn.harmonic (h : ClosedOn K Ω f) :
    WeakHarmonicOn D Ω (fun x => (f x).re) ∧ WeakHarmonicOn D Ω (fun x => (f x).im) := by
  have h0 : ContMDiff Iᵣ R ∞ (fun _ : X => (0 : ℝ)) := contMDiff_const
  have c0 : HasCompactSupport (fun _ : X => (0 : ℝ)) := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty fun _ hx => (hx rfl).elim
  have he (x : X) : D.laplacian (fun _ => 0) x = 0 := by
    simpa using D.laplacian_const_mul 0 (fun _ => 1) x
  constructor
  · intro a ha ca sa
    have h := h _ (dbar_smooth K ha h0) (dbar_support K ca c0)
      (support_dbar_test K (⟨a,ha,ca,sa⟩ : EnergyTest D Ω) ⟨_,h0,c0,by simp⟩)
    rw [pairing_laplacian K _ _ ha h0] at h
    simpa only [he,mul_zero,add_zero,neg_eq_zero] using h
  · intro b hb cb sb
    have h := h _ (dbar_smooth K h0 hb) (dbar_support K c0 cb)
      (support_dbar_test K (⟨_,h0,c0,by simp⟩ : EnergyTest D Ω) ⟨b,hb,cb,sb⟩)
    rw [pairing_laplacian K _ _ h0 hb] at h
    simpa only [he,mul_zero,zero_add,neg_eq_zero] using h

theorem ClosedOn.components (hm : 0 < m) (h : ClosedOn K Ω f)
    (ho : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) (hf : MemLp f 2 g.volumeMeasure)
    {W : Set X} (hW : IsOpen W) (hc : IsCompact (closure W)) (hs : closure W ⊆ Ω) :
    ∃ a b : X → ℝ, ContMDiffOn Iᵣ R ∞ a W ∧ ContMDiffOn Iᵣ R ∞ b W ∧
      (a =ᵐ[g.volumeMeasure.restrict W] fun z => (f z).re) ∧
      (b =ᵐ[g.volumeMeasure.restrict W] fun z => (f z).im) := by
  obtain ⟨hr,hi⟩ := h.harmonic K
  have h0 : MemLp (fun x => halfWeight (fun _ => 0) x • f x) 2 g.volumeMeasure := by
    simpa [halfWeight] using hf
  obtain ⟨u,v,hv⟩ := (h.equation K).energy_lift K hm contMDiff_const h0 ho hcΩ hc hs
  have h₁ : W ⊆ Ω := subset_closure.trans hs
  have heq : ∀ᵐ z ∂g.volumeMeasure.restrict W, toL2 D Ω u z = (f z).re ∧
      toL2 D Ω v z = (f z).im := by
    filter_upwards [hv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hW.measurableSet] with z hz hw
    exact hz (subset_closure hw)
  obtain ⟨a,ha,ea⟩ := interior_harmonic_representative hm hW h₁ u
    (f := fun z => (f z).re) (fun y hy cy sy => hr y hy cy (sy.trans h₁))
    (heq.mono fun _ h => h.1)
  obtain ⟨b,hb,eb⟩ := interior_harmonic_representative hm hW h₁ v
    (f := fun z => (f z).im) (fun y hy cy sy => hi y hy cy (sy.trans h₁))
    (heq.mono fun _ h => h.2)
  exact ⟨a,b,ha,hb,ea,eb⟩

theorem ClosedOn.dbar_zero (h : ClosedOn K Ω f)
    {U : Set X} (hU : IsOpen U) (hs : U ⊆ Ω)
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
    refine Eq.trans (pairing_local K _ hZ ?_) (h _ hZ cZ (sZ.trans hs))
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

theorem ClosedOn.smooth_interior (hm : 0 < m) (h : ClosedOn K Ω f)
    (ho : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) (hf : MemLp f 2 g.volumeMeasure)
    {U : Set X} (hU : IsOpen U) (hc : IsCompact (closure U)) (hs : closure U ⊆ Ω) :
    ∃ u : X → ℂ, u =ᵐ[g.volumeMeasure.restrict U] f ∧ ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u ∧
      ∀ x ∈ U, ∀ v, mvfderiv Iᵣ u x (K.J x v) = Complex.I * mvfderiv Iᵣ u x v := by
  obtain ⟨W,hW,hsub,hc',hs'⟩ := buffer_open hc ho hs
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.components K hm ho hcΩ hf hW hc' hs'
  obtain ⟨A,hA,_,hA'⟩ := weight_extension hW ha hc hsub
  obtain ⟨B,hB,_,hB'⟩ := weight_extension hW hb hc hsub
  let u := fun x => (A x : ℂ) + Complex.I * (B x : ℂ)
  have hu : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp hA).add
      ((Complex.I • Complex.ofRealCLM).contDiff.contMDiff.comp hB)
  have hUW : U ⊆ W := subset_closure.trans hsub
  have he : u =ᵐ[g.volumeMeasure.restrict U] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUW ea,
      ae_restrict_of_ae_restrict_of_subset hUW eb,ae_restrict_mem hU.measurableSet] with x hx hy hxu
    change (A x : ℂ) + Complex.I * (B x : ℂ) = f x
    rw [(hA' x (subset_closure hxu)).self_of_nhds,(hB' x (subset_closure hxu)).self_of_nhds,
      hx,hy,mul_comm,Complex.re_add_im]
  refine ⟨u,he,hu,fun x hx v => complex_linear_of_dbar_zero_at K hu ?_ v⟩
  exact h.dbar_zero K hU (subset_closure.trans hs)
    (smooth_parts hu).1 (smooth_parts hu).2
    (he.mono fun _ hh => congrArg Complex.re hh)
    (he.mono fun _ hh => congrArg Complex.im hh) hx

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
