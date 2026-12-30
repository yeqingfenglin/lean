import KahlerRigidity.WeightedCaccioppoliEstimate
import PoincareLib.Geometry.Riemannian.Heat.Energy.Cutoff
import PoincareLib.Geometry.Riemannian.Heat.Energy.VolumeSupport

/-!
# Vanishing of the distributional antiholomorphic derivative

On a complete manifold, the gradient cost in the weighted Caccioppoli
inequality tends to zero. Testing the resulting unweighted identity
against gradients gives both distributional scalar equations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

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



variable [PreconnectedSpace X]

/-- Let the cutoff radius tend to infinity while keeping the test field fixed. -/
theorem weak_closed {φ : X → ℝ} {f : X → ℂ} {Z : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    (hr : LocalEnergy D (fun x => (f x).re)) (hi : LocalEnergy D (fun x => (f x).im))
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z) :
    pairing K (fun _ => 0) Z (fun z => (f z).re) (fun z => (f z).im) = 0 := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    exact integral_eq_zero_of_ae (Eventually.of_forall fun z => isEmptyElim z)
  | inr he =>
    obtain ⟨o⟩ := he
    obtain ⟨r₀,h₀⟩ := cZ.isCompact.exists_bound_of_continuousOn
      (g.continuous_toReal_edist o).continuousOn
    let a := ∫ z, ‖f z‖^2 * Real.exp (-φ z) ∂g.volumeMeasure
    let b := form g (fun z => -φ z) Z Z
    have hlim : Tendsto (fun r : ℝ => heatCutoffConstant/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim' : Tendsto (fun r : ℝ => 2*(heatCutoffConstant/r)^2*a*b) atTop (𝓝 0) := by
      simpa using (((hlim.pow 2).const_mul 2).mul_const a).mul_const b
    refine eq_zero_of_pow_eq_zero (le_antisymm ?_ (sq_nonneg _))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
    filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop r₀] with r h h'
    obtain ⟨χ,hχ,cχ,-,hone,-,hgrad⟩ := D.exists_intrinsic_ball_cutoff hc o h
    apply caccioppoli K hφ hf hr hi hZ cZ hχ cχ _ (sq_nonneg _) hgrad
    intro z hz
    exact hone z ((le_abs_self _).trans ((h₀ _ hz).trans h'))

omit [PreconnectedSpace X] in
theorem pairing_laplacian {a b : X → ℝ} (u v : X → ℝ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) :
    pairing K (fun _ => 0) (dbar K a b) u v =
      -(∫ x, u x * D.laplacian a x + v x * D.laplacian b x ∂g.volumeMeasure) := by
  have hb' : ContMDiff Iᵣ R ∞ (fun z => (-1) * b z) := contMDiff_const.mul hb
  rw [pairing,← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [adjoint,rotate_dbar K a b,divergence_dbar K ha hb,divergence_dbar K hb' ha,
    D.laplacian_const_mul,mvfderiv_const,zero_apply,neg_zero,Real.exp_zero]
  ring

/-- Both scalar parts of the weak solution are distributionally harmonic. -/
theorem weak_harmonic {φ : X → ℝ} {f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    (hr : LocalEnergy D (fun x => (f x).re)) (hi : LocalEnergy D (fun x => (f x).im)) :
    WeakHarmonic D (fun x => (f x).re) ∧ WeakHarmonic D (fun x => (f x).im) := by
  have h0 : ContMDiff Iᵣ R ∞ (fun _ : X => (0 : ℝ)) := contMDiff_const
  have c0 : HasCompactSupport (fun _ : X => (0 : ℝ)) := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty fun _ hx => (hx rfl).elim
  have he (x : X) : D.laplacian (fun _ => 0) x = 0 := by
    simpa using D.laplacian_const_mul 0 (fun _ => 1) x
  constructor
  · intro a ha ca
    have h := weak_closed K hφ hc hf hr hi (dbar_smooth K ha h0) (dbar_support K ca c0)
    rw [pairing_laplacian K _ _ ha h0] at h
    simpa only [he,mul_zero,add_zero,neg_eq_zero] using h
  · intro b hb cb
    have h := weak_closed K hφ hc hf hr hi (dbar_smooth K h0 hb) (dbar_support K c0 cb)
    rw [pairing_laplacian K _ _ h0 hb] at h
    simpa only [he,mul_zero,zero_add,neg_eq_zero] using h

omit [PreconnectedSpace X] in
theorem localEnergy_smooth (D : LeviCivitaData g) {u : X → ℝ}
    (hu : ContMDiff Iᵣ R ∞ u) : LocalEnergy D u := by
  intro Ω _ _ χ
  let a : EnergyTest D Ω := ⟨fun x => χ x * u x,χ.smooth.mul hu,
    χ.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans χ.support_subset⟩
  refine ⟨a,?_⟩
  rw [toL2_coe]
  exact a.memLp.coeFn_toLp

omit [PreconnectedSpace X] in
theorem localEnergy_smooth_ae (D : LeviCivitaData g) {u v : X → ℝ}
    (hu : ContMDiff Iᵣ R ∞ u) (he : u =ᵐ[g.volumeMeasure] v) : LocalEnergy D v := by
  intro Ω hΩ hΩ' χ
  obtain ⟨w,hw⟩ := localEnergy_smooth D hu Ω hΩ hΩ' χ
  refine ⟨w,hw.trans ?_⟩
  filter_upwards [he] with x hx
  exact congrArg (χ x * ·) hx

/-- Testing with a compact multiple of the smooth representative's own
antiholomorphic derivative detects every nonzero value of that derivative. -/
theorem representative_dbar_zero {φ a b : X → ℝ} {f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ea : a =ᵐ[g.volumeMeasure] fun z => (f z).re)
    (eb : b =ᵐ[g.volumeMeasure] fun z => (f z).im)
    (x : X) : dbar K a b x = 0 := by
  let V := dbar K a b
  have hV := dbar_smooth K ha hb
  obtain ⟨χ,hχ,cχ,hn,hone,-,-⟩ := D.exists_intrinsic_ball_cutoff hc x (le_refl 1)
  have hself : g.edist x x = 0 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    simp only [RiemannianMetric.edist,Manifold.riemannianEDist_self]
  have hχx : χ x = 1 := hone x (by simp [hself])
  let Z : TM := fun y => χ y • V y
  have hZ : ContMDiff Iᵣ IT ∞ (T% Z) := fun z => (hχ z).smul_section (hV z)
  have cZ : HasCompactSupport Z := by
    refine HasCompactSupport.of_support_subset_isCompact cχ.isCompact fun z hz => ?_
    by_contra hn'
    exact hz (by simp [Z,image_eq_zero_of_notMem_tsupport hn'])
  have hz : pairing K (fun _ => 0) Z a b = 0 :=
    (pairing_eq K ea eb).trans (weak_closed K hφ hc hf (localEnergy_smooth_ae D ha ea)
      (localEnergy_smooth_ae D hb eb) hZ cZ)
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

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] in
theorem isCR_of_dbar_zero {a b : X → ℝ} (h : ∀ x, dbar K a b x = 0) : K.IsCR a b := by
  intro x w
  have hw := congrArg (fun v => g.inner x v (K.J x w)) (h x)
  simp only [dbar,map_add,add_apply,K.isometry,D.inner_gradient,map_zero,zero_apply] at hw
  exact eq_neg_of_add_eq_zero_left hw

theorem representative_isCR {φ a b : X → ℝ} {f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ea : a =ᵐ[g.volumeMeasure] fun z => (f z).re)
    (eb : b =ᵐ[g.volumeMeasure] fun z => (f z).im) : K.IsCR a b :=
  isCR_of_dbar_zero K (representative_dbar_zero K hφ hc hf ha hb ea eb)

theorem smooth_dbar_zero {φ : X → ℝ} {f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    (hs : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ f) (x : X) :
    dbar K (fun y => (f y).re) (fun y => (f y).im) x = 0 :=
  representative_dbar_zero K hφ hc hf (smooth_parts hs).1 (smooth_parts hs).2
    Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl x


open private part from KahlerRigidity.UniformWeight

omit [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X] in
theorem complex_linear_of_isCR {u : X → ℂ} (hu : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u)
    (h : K.IsCR (fun x => (u x).re) (fun x => (u x).im)) (x : X) (w : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ u x (K.J x w) = Complex.I * mvfderiv Iᵣ u x w := by
  change K.IsCR (Complex.reCLM ∘ u) (Complex.imCLM ∘ u) at h
  apply Complex.ext
  · simpa only [part (hu x),Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_re]
      using h x w
  · simpa only [part (hu x),Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_im]
      using K.cr_im h x w

/-- A smooth representative of a weighted weak solution is intrinsically holomorphic. -/
theorem representative_complex_linear {φ : X → ℝ} {u f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    (hu : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u) (e : u =ᵐ[g.volumeMeasure] f)
    (x : X) (w : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ u x (K.J x w) = Complex.I * mvfderiv Iᵣ u x w := by
  apply complex_linear_of_isCR K hu _ x w
  exact representative_isCR K hφ hc hf (smooth_parts hu).1 (smooth_parts hu).2
    (e.mono fun _ he => congrArg Complex.re he) (e.mono fun _ he => congrArg Complex.im he)


/-- Assemble the two scalar representatives and recover the complex linearity
required by the holomorphic chart criterion. -/
theorem joint_representative {φ : X → ℝ} {f : X → ℂ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hc : MetricComplete g) (hf : WeakSolution K φ f)
    {a b : X → ℝ} (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ea : a =ᵐ[g.volumeMeasure] fun z => (f z).re)
    (eb : b =ᵐ[g.volumeMeasure] fun z => (f z).im) :
    ∃ u : X → ℂ, u =ᵐ[g.volumeMeasure] f ∧ ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u ∧
      ∀ x w, mvfderiv Iᵣ u x (K.J x w) = Complex.I * mvfderiv Iᵣ u x w := by
  let u := fun x => (a x : ℂ) + Complex.I * (b x : ℂ)
  have hs : ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ u :=
    (Complex.ofRealCLM.contDiff.contMDiff.comp ha).add
      ((Complex.I • Complex.ofRealCLM).contDiff.contMDiff.comp hb)
  have he : u =ᵐ[g.volumeMeasure] f := by
    filter_upwards [ea,eb] with x hx hy
    change (a x : ℂ) + Complex.I * (b x : ℂ) = f x
    rw [hx,hy,mul_comm,Complex.re_add_im]
  exact ⟨u,he,hs,representative_complex_linear K hφ hc hf hs he⟩


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
