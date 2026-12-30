import KahlerRigidity
import Applications.SectionFourIdentification
import Applications.KahlerCompactness

/-!
Why the subsequence in Lemma 4.1 matters if the comparison
maps are fixed in advance. On C times the projective line, use the full
two-dimensional space O_1. Compare even scales in the complex orientation
and odd scales in the reverse orientation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 180000
open PoincareMT Filter Set Manifold MeasureTheory Metric
open scoped Manifold Bundle Topology ContDiff ENNReal ComplexConjugate
open KahlerRigidity KahlerRigidity.CompactFactor KahlerRigidity.CompactFactor.ProjectiveLine
open KahlerRigidity.ExampleMetric KahlerRigidity.ExampleMetric.ProductGeometry
open KahlerRigidity.CheegerColding

namespace KahlerRigidity.PaperSupplement.Alternating

local notation "Z" => (Base 1 × OnePoint ℂ)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "c₀" => ProductGeometry.coordinates (Fin 1)
local notation "q₀" => ((↑(1:ℂ)) : OnePoint ℂ)

attribute [-instance] Prod.pseudoMetricSpaceMax Prod.metricSpaceMax

local instance realZ : ChartedSpace (RealModel (2*(Fintype.card (Fin 1)+1))) Z := realAtlas c₀
local instance smoothZ : IsManifold (𝓡 (2*(Fintype.card (Fin 1)+1))) ∞ Z := realManifold c₀
local instance complexZ : ChartedSpace (Fin (1+1) → ℂ) Z := coordinateAtlas 1
local instance metricZ : MetricSpace Z := (globalMetric c₀).toMetricSpace

private theorem vertical_patch {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) (x : Base 1) (z : ℂ) (hz : dist z 0 ≤ 1) :
    dist (x,e.symm z) (x,e.symm 1) ≤ 4 := by
  have h := patch_intrinsic_le c₀ he ((splitCoordinates c₀).symm (z,x))
    ((splitCoordinates c₀).symm (1,x))
  rw [patch_symm_apply,patch_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  refine (h.trans (pathDist_upper (by norm_num) _ _)).trans ?_
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  have h₁ := dist_triangle z 0 1
  rw [dist_zero_left,norm_one] at h₁
  linarith only [h₁,hz]

theorem vertical (x : Base 1) (q : OnePoint ℂ) : dist (x,q) (x,q₀) ≤ 4 := by
  by_cases h : q ∈ affine.symm '' closedBall (0:ℂ) 1
  · obtain ⟨z,hz,rfl⟩ := h
    exact vertical_patch (e:=affine) (Or.inl rfl) x z (mem_closedBall.mp hz)
  have h' : q ∈ polar.symm '' ball (0:ℂ) 1 := by rw [hemisphere_partition]; exact h
  obtain ⟨z,hz,rfl⟩ := h'
  have hq := vertical_patch (e:=polar) (Or.inr rfl) x z (mem_ball.mp hz).le
  rwa [polar_symm 1,reciprocal_coe one_ne_zero,inv_one] at hq

def line : ℂ ≃ₗᵢ[ℂ] Base 1 := by
  unfold Base
  rw [← Module.finrank_self ℂ]
  exact (stdOrthonormalBasis ℂ ℂ).repr

def plane : ℂ ≃ₗᵢ[ℝ] E := by
  rw [← Complex.finrank_real_complex]
  exact (stdOrthonormalBasis ℝ ℂ).repr

def p : Z := (0,q₀)

theorem dimension : Module.finrank ℂ (O (1+1) p 1) = 2 := by
  exact intrinsic_dimension c₀ 1 q₀

private def param (z : ℂ) : Z := (line z,q₀)

theorem affine_member (a b : ℂ) :
    (fun x : Z => a + b * line.symm x.1) ∈ O (1+1) p 1 := by
  apply mem_growthSpace.mpr
  constructor
  · apply (differentiable_rechart 1 _).mpr
    exact mdifferentiable_const.add (mdifferentiable_const.mul
      (line.symm.toContinuousLinearEquiv.differentiable.mdifferentiable.comp mdifferentiable_fst))
  refine ⟨‖a‖+‖b‖,by positivity,fun x => ?_⟩
  have hx : dist (0:Base 1) x.1 ≤ dist p x := dist_base_le_intrinsic c₀ p x
  rw [dist_zero_left] at hx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,line.symm.norm_map,pow_one]
  nlinarith [norm_nonneg b,norm_nonneg a,dist_nonneg (x:=p) (y:=x)]

theorem affine_form {f : Z → ℂ} (hf : f ∈ O (1+1) p 1) :
    ∃ a b : ℂ, ∀ z, f (param z) = a + b * z := by
  let V := O (1+1) p 1
  have hd : Module.finrank ℂ V = 2 := dimension
  let _ : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by omega)
  let L : V →ₗ[ℂ] ℂ × ℂ :=
    ((LinearMap.proj (R:=ℂ) (φ:=fun _ : Z => ℂ) (param 0)).comp V.subtype).prod
    ((LinearMap.proj (R:=ℂ) (φ:=fun _ : Z => ℂ) (param 1)).comp V.subtype)
  let G (a b : ℂ) : V := ⟨_,affine_member a b⟩
  have hG (a b : ℂ) : L (G a b) = (a,a+b) := by
    change (a + b * line.symm (line 0),a + b * line.symm (line 1)) = _
    simp
  have hi : Function.Injective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℂ V = Module.finrank ℂ (ℂ × ℂ) by simp [hd])).mpr
    rintro ⟨a,b⟩
    exact ⟨G a (b-a),by rw [hG,add_sub_cancel]⟩
  let a := f (param 0)
  let b := f (param 1)
  have h : (⟨f,hf⟩ : V) = G a (b-a) := hi (by rw [hG,add_sub_cancel];rfl)
  refine ⟨a,b-a,fun z => ?_⟩
  have hv : f (param z) = a + (b-a) * line.symm (line z) :=
    congrArg (fun u : V => u.val (param z)) h
  rwa [line.symm_apply_apply] at hv

def direction (i : ℕ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if i % 2 = 0 then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE

def radius (i : ℕ) : ℝ := (i:ℝ)+1

theorem pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

theorem grows : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

def sample (i : ℕ) (z : E) : Z :=
  param ((radius i : ℂ) * direction i (plane.symm z))

theorem base (i : ℕ) : sample i 0 = p := by simp [sample,param,p]

theorem isometric (i : ℕ) (z w : E) :
    dist (sample i z) (sample i w) / radius i = dist z w := by
  unfold sample param
  rw [show ∀ a b : Base 1, dist (a,q₀) (b,q₀) = dist a b from
    fun a b => horizontal_isometry c₀ a b q₀,line.isometry.dist_eq,dist_eq_norm,← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos i),← dist_eq_norm,
    (direction i).isometry.dist_eq,plane.symm.isometry.dist_eq,mul_div_cancel_left₀ _ (pos i).ne']

theorem covers (i : ℕ) (x : Z) :
    ∃ z : E, dist z 0 ≤ dist x (sample i 0) / radius i ∧ dist x (sample i z) ≤ 4 := by
  have hs : Function.Surjective (fun z => (sample i z).1) := by
    intro a
    refine ⟨plane ((direction i).symm (line.symm a / (radius i:ℂ))),?_⟩
    simp [sample,param,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pos i).ne')]
  obtain ⟨z,hz⟩ := hs x.1
  have h : sample i z = (x.1,q₀) := Prod.ext hz rfl
  refine ⟨z,?_,h.symm ▸ vertical x.1 x.2⟩
  rw [← isometric i z 0,h,base]
  apply div_le_div_of_nonneg_right _ (pos i).le
  exact (horizontal_isometry c₀ x.1 0 q₀).le.trans (dist_base_le_intrinsic c₀ x p)

def comparisons : KahlerRigidity.CheegerColding.BlowDown Z (0 : E) where
  sample := sample
  scale := radius
  pos := pos
  grows := grows
  approx R _ ε hε := by
    filter_upwards [grows.eventually (eventually_ge_atTop (4/ε))] with i hi
    constructor
    · intro z w _ _
      rw [isometric,sub_self,abs_zero]
      exact hε.le
    intro x _
    obtain ⟨z,hz,h⟩ := covers i x
    refine ⟨z,hz.trans (le_add_of_nonneg_right hε.le),(div_le_iff₀ (pos i)).mpr ?_⟩
    rw [mul_comm]
    exact h.trans ((div_le_iff₀ hε).mp hi)

theorem measured :
    _root_.CheegerColding.BlowDown.NormalizedLimit (0 : E) (globalMetric c₀).volumeMeasure
      (_root_.CheegerColding.BlowDown.unitVolume 2) comparisons.radii comparisons.sample := by
  have A : _root_.CheegerColding.BlowDown.Approximates (0 : E)
      comparisons.radii comparisons.sample :=
    fun R hR ε hε => (comparisons.approx R hR ε hε).mono fun _ h =>
      _root_.CheegerColding.KahlerBridge.ballApprox_iff.mpr h
  obtain ⟨_,hX,_,_,hb,hc,hd,_⟩ := intrinsic_sharpness 1
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (3+1))) Z := realZ
  let _ : IsManifold (𝓡 (3+1)) ∞ Z := smoothZ
  exact A.euclidean_measured ((globalStructure c₀).ricciSource (m:=3) hc hd hb)

/-- Even and odd charts give opposite complex orientations. -/
private theorem fixed_direction (F : ℂ → ℂ) (a b : ℕ → ℂ)
    (h : ∀ z : ℂ, Tendsto (fun i => a i + b i * direction i z) atTop (𝓝 (F z))) :
    ∀ z, F z = F 0 := by
  have ha : Tendsto a atTop (𝓝 (F 0)) := by simpa using h 0
  have h1 (i : ℕ) : direction i 1 = 1 := by simp [direction]; split <;> simp
  have hb : Tendsto b atTop (𝓝 (F 1 - F 0)) := by
    simpa [h1] using (h 1).sub ha
  have he : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => by simp only [id_eq]; omega) tendsto_id
  have ho : Tendsto (fun i : ℕ => 2*i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by simp only [id_eq]; omega) tendsto_id
  have pos (z : ℂ) : F z = F 0 + (F 1 - F 0)*z := by
    apply tendsto_nhds_unique ((h z).comp he)
    simpa [Function.comp_def,direction] using
      (ha.comp he).add ((hb.comp he).mul (tendsto_const_nhds (x:=z)))
  have neg (z : ℂ) : F z = F 0 + (F 1 - F 0)*conj z := by
    apply tendsto_nhds_unique ((h z).comp ho)
    simpa [Function.comp_def,direction,Nat.add_mod] using
      (ha.comp ho).add ((hb.comp ho).mul (tendsto_const_nhds (x:=conj z)))
  have hdiff := (pos Complex.I).symm.trans (neg Complex.I)
  rw [Complex.conj_I,mul_neg,add_right_inj] at hdiff
  have hz : F 1 - F 0 = 0 := by
    apply (mul_eq_zero.mp (show (F 1 - F 0) * Complex.I = 0 from ?_)).resolve_right
      Complex.I_ne_zero
    linear_combination (1/2:ℂ) * hdiff
  intro z
  rw [pos z,hz,zero_mul,add_zero]

/-- Pointwise convergence already forces the limit to be constant. -/
theorem only_constants (F : E → ℂ) (f : ℕ → Z → ℂ) (hf : ∀ i, f i ∈ O (1+1) p 1)
    (hc : ∀ z, Tendsto (fun i => f i (sample i z)) atTop (𝓝 (F z))) :
    ∀ z, F z = F 0 := by
  choose a b hab using fun i => affine_form (hf i)
  have ht := fixed_direction (F ∘ plane) a (fun i => b i * (radius i:ℂ)) (by
    intro z
    simpa only [Function.comp_apply,sample,plane.symm_apply_apply,hab,mul_assoc] using hc (plane z))
  intro z
  simpa using ht (plane.symm z)

/-- With prescribed comparisons there is no full-sequence version even
if the approximants need only lie in O_1 and convergence is only pointwise. -/
theorem no_two_dimensional_limit :
    Module.finrank ℂ (O (1+1) p 1) = 2 ∧
    ¬ ∃ W : Submodule ℂ (E → ℂ), Module.finrank ℂ W = 2 ∧
      ∀ u ∈ W, ∃ f : ℕ → Z → ℂ, (∀ i, f i ∈ O (1+1) p 1) ∧
        ∀ z, Tendsto (fun i => f i (comparisons.sample i z)) atTop (𝓝 (u z)) := by
  refine ⟨dimension,?_⟩
  rintro ⟨W,hW,h⟩
  let L : W →ₗ[ℂ] ℂ := (LinearMap.proj (R:=ℂ) (φ:=fun _ : E => ℂ) 0).comp W.subtype
  have hi : Function.Injective L := by
    intro u v huv
    obtain ⟨a,ha,ha'⟩ := h u.val u.property
    obtain ⟨b,hb,hb'⟩ := h v.val v.property
    apply Subtype.ext
    funext z
    rw [only_constants _ a ha ha' z,only_constants _ b hb hb' z]
    exact huv
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [hW,Module.finrank_self] at hle
  omega

/-- Retain the exact chart convergence in the statement of Lemma 4.1. -/
def twoLimits (φ : ℕ → ℕ) : Prop :=
  ∃ W : Submodule ℂ (E → ℂ), Module.finrank ℂ W = 2 ∧
    ∀ u ∈ W, ∃ f : ℕ → Z → ℂ, (∀ i, f i ∈ O (1+1) p 1) ∧
      comparisons.ChartConvergence (IsometryEquiv.refl E) φ f u

theorem subsequence_matters :
    (∃ φ, StrictMono φ ∧ twoLimits φ) ∧ ¬ twoLimits id := by
  constructor
  · obtain ⟨hi,hX,hn,ha,hb,hc,hd,_⟩ := intrinsic_sharpness 1
    let _ : NoncompactSpace Z := hn one_pos
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin (3+1))) Z := realZ
    let _ : IsManifold (𝓡 (3+1)) ∞ Z := smoothZ
    obtain ⟨φ,hφ,W,hW,_,hlim,_⟩ :=
      (globalStructure c₀).lemma_4_1_and_4_3 (m:=3) (n:=1+1) (d:=1) (r:=2)
        ha rfl hc hd hb comparisons (fun _ => p) (fun _ => O (1+1) p 1)
          (fun _ => le_rfl) (fun _ => dimension.ge)
    refine ⟨φ,hφ,W,hW,fun u hu => ?_⟩
    obtain ⟨_,f,hf,_,hl,_⟩ := hlim u hu
    exact ⟨f,hf,hl⟩
  · rintro ⟨W,hW,h⟩
    refine no_two_dimensional_limit.2 ⟨W,hW,fun u hu => ?_⟩
    obtain ⟨f,hf,hl⟩ := h u hu
    refine ⟨f,hf,fun z => ?_⟩
    exact (hl.compact {z} isCompact_singleton).tendsto_at (mem_singleton z)

/-- The square in Lemma 4.3 really can increase the growth order. -/
theorem square_needs_degree_two :
    ∃ f ∈ O (1+1) p 1, f ^ 2 ∈ O (1+1) p 2 ∧ f ^ 2 ∉ O (1+1) p 1 := by
  let f : Z → ℂ := fun x => line.symm x.1
  have hf : f ∈ O (1+1) p 1 := by simpa [f] using affine_member 0 1
  refine ⟨f,hf,square_mem_growthSpace hf,?_⟩
  intro h
  obtain ⟨a,b,hab⟩ := affine_form h
  have eq (z : ℂ) : z ^ 2 = a + b*z := by simpa [f,param] using hab z
  have ha : a = 0 := by simpa using (eq 0).symm
  have hb : b = 1 := by simpa [ha] using (eq 1).symm
  have hneg := eq (-1)
  norm_num [ha,hb] at hneg

/-- Rotating or reflecting the comparison coordinates separately at each
scale allows every affine limit on the entire sequence. The pullbacks
are equal to their limits, even before taking a limit. -/
theorem aligned_samples :
    ∃ T : ℕ → E ≃ₗᵢ[ℝ] E, ∀ a b : ℂ, ∃ f : ℕ → Z → ℂ,
      (∀ i, f i ∈ O (1+1) p 1) ∧
      ∀ i z, f i (comparisons.sample i (T i z)) = a + b * plane.symm z := by
  refine ⟨fun i => (plane.symm.trans (direction i).symm).trans plane,fun a b =>
    ⟨fun i x => a + b / (radius i : ℂ) * line.symm x.1,
      fun i => affine_member _ _,fun i z => ?_⟩⟩
  have hr : (radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos i).ne'
  simp only [comparisons,sample,param,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [← mul_assoc,div_mul_cancel₀ _ hr]

end KahlerRigidity.PaperSupplement.Alternating
