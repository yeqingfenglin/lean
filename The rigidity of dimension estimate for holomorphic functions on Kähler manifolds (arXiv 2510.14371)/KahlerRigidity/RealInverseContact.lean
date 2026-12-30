import KahlerRigidity.LiuAtlas
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity
import PoincareLib.Geometry.Riemannian.ScalarOperators.Scaling
import PoincareLib.Geometry.Riemannian.ScalarOperators.Extrema.FiniteRegularity
import PoincareLib.Geometry.Riemannian.Comparison.Hessian.Locality

/-!
# A maximum test with holomorphic transverse penalties

The common kernel of at most n minus one holomorphic differentials
contains a complex line. On that line a squared holomorphic penalty
has zero Levi trace. A strictly convex test function thus rules out a
local maximum even at a singular point of the chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Metric
open scoped Topology ContDiff ComplexConjugate

namespace KahlerRigidity.RealInverse

open PoincareMT PoincareMT.RiemannianMetric Liu
open scoped Manifold Bundle

variable {m n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

local notation "IR" => (𝓡 m)
local notation "Iℝ" => 𝓘(ℝ, ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

private theorem hessian_add (D : LeviCivitaData g) {f h : X → ℝ} {x : X}
    (hf : ContMDiffAt IR Iℝ ∞ f x) (hh : ContMDiffAt IR Iℝ ∞ h x)
    (v : TangentSpace IR x) :
    D.hessian (fun y => f y + h y) x v v = D.hessian f x v v + D.hessian h x v v := by
  have hgf := (D.contMDiffAt_gradient hf).mdifferentiableAt (by simp)
  have hgh := (D.contMDiffAt_gradient hh).mdifferentiableAt (by simp)
  have hsum : ContMDiffAt IR Iℝ ∞ (fun y => f y + h y) x := hf.add hh
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have hhn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have heq : D.gradient (fun y => f y + h y) =ᶠ[𝓝 x] D.gradient f + D.gradient h := by
    filter_upwards [hfn, hhn] with y hfy hhy
    exact D.gradient_add (hfy.mdifferentiableAt (by simp)) (hhy.mdifferentiableAt (by simp))
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.contMDiffAt_gradient hsum).mdifferentiableAt (by simp))
    (mdifferentiableAt_add_section hgf hgh) (by simp) heq
  rw [D.hessian_eq_inner_connection_gradient hsum,
    D.hessian_eq_inner_connection_gradient hf, D.hessian_eq_inner_connection_gradient hh,
    congrArg (fun F => F v) hc, D.connection.isCovariantDerivativeOn.add hgf hgh]
  simp only [add_apply, map_add]

/-- A smooth function with zero trace on one complex line. -/
private def Null {x : X} (v : TangentSpace IR x) (f : X → ℝ) : Prop :=
  ContMDiffAt IR Iℝ ∞ f x ∧ D.hessian f x v v + D.hessian f x (K.J x v) (K.J x v) = 0

variable {K} {x : X} {v : TangentSpace (𝓡 m) x} {f h : X → ℝ}

private theorem Null.add (hf : Null K v f) (hh : Null K v h) :
    Null K v (fun y => f y + h y) := by
  refine ⟨hf.1.add hh.1, ?_⟩
  rw [hessian_add D hf.1 hh.1,hessian_add D hf.1 hh.1]
  linarith [hf.2,hh.2]

private theorem Null.scale (hf : Null K v f) (a : ℝ) :
    Null K v (fun y => a * f y) := by
  refine ⟨contMDiffAt_const.mul hf.1, ?_⟩
  rw [D.hessian_const_mul,D.hessian_const_mul,← mul_add,hf.2,mul_zero]

private theorem Null.square (hf : Null K v f) (hv : mvfderiv IR f x v = 0)
    (hw : mvfderiv IR f x (K.J x v) = 0) :
    Null K v (fun y => f y * f y) := by
  refine ⟨hf.1.mul hf.1, ?_⟩
  rw [D.hessian_mul_at hf.1 hf.1,D.hessian_mul_at hf.1 hf.1,hv,hw]
  linear_combination 2 * f x * hf.2

private theorem null_sum {ι : Type*} (s : Finset ι)
    {p : ι → X → ℝ} (hp : ∀ i, Null K v (p i)) :
    Null K v (fun y => ∑ i ∈ s, p i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contMDiffAt_const,?_⟩
    have hz (w : TangentSpace IR x) : D.hessian (fun _ => 0) x w w = 0 := by
      simpa using D.hessian_const_mul 0 (fun _ => 1) x w w
    rw [hz,hz,zero_add]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

omit [IsManifold (𝓡 m) ∞ X] in
private theorem parts {F : X → ℂ} (hF : ContMDiffAt IR Iℂ ∞ F x) (L : ℂ →L[ℝ] ℝ)
    (w : TangentSpace IR x) : mvfderiv IR (L ∘ F) x w = L (mvfderiv IR F x w) := by
  rw [mvfderiv_comp x L.differentiableAt.mdifferentiableAt (hF.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply,mvfderiv,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {U : Set X} {F : X → ℂ} (K)
local notation "IC" => 𝓘(ℂ, Fin n → ℂ)

private theorem null_parts (ha : K.AtlasCompatible n) (ho : IsOpen U)
    (hF : MDifferentiableOn IC 𝓘(ℂ,ℂ) F U) (hx : x ∈ U) (w : TangentSpace IR x) :
    Null K w (fun y => (F y).re) ∧ Null K w (fun y => (F y).im) := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha ho hF
  obtain ⟨hu,hv⟩ := ParallelComplexStructure.smooth_parts_on hs
  obtain ⟨ht,ht'⟩ := K.hessian_pair_on ho hu hv
    (K.isCR_of_mvfderiv_on ho hs hl) hx w
  exact ⟨⟨hu.contMDiffAt (ho.mem_nhds hx),ht⟩,hv.contMDiffAt (ho.mem_nhds hx),ht'⟩

private theorem null_norm_sq (ha : K.AtlasCompatible n) (ho : IsOpen U)
    (hF : MDifferentiableOn IC 𝓘(ℂ,ℂ) F U) (hx : x ∈ U) (w : TangentSpace IR x)
    (hw : mvfderiv IR F x w = 0) : Null K w (fun y => ‖F y‖ ^ 2) := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha ho hF
  have h := hs.contMDiffAt (ho.mem_nhds hx)
  obtain ⟨hu,hv⟩ := null_parts K ha ho hF hx w
  have hh (L : ℂ →L[ℝ] ℝ) :
      mvfderiv IR (L ∘ F) x w = 0 ∧ mvfderiv IR (L ∘ F) x (K.J x w) = 0 := by
    rw [parts h,parts h,hl _ hx,hw]
    simp
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (hu.square (hh Complex.reCLM).1 (hh Complex.reCLM).2).add
    (hv.square (hh Complex.imCLM).1 (hh Complex.imCLM).2)

omit [IsManifold (𝓡 m) ∞ X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
private theorem kernel (hdim : m = 2*n) (H : Fin n → X → ℂ) (i : Fin n)
    (hi : ∀ y, H i y = 0) (x : X) :
    ∃ w : TangentSpace IR x, w ≠ 0 ∧ ∀ j, mvfderiv IR (H j) x w = 0 := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin n → ℂ) :=
    LinearMap.pi fun j => (mvfderiv IR (H j) x).toLinearMap
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (Fin n → ℂ) := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,hdim,mul_comm]
  have hn : ¬Function.Injective L := by
    intro hinj
    obtain ⟨w,hw⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hinj (fun _ => 1)
    have h : mvfderiv IR (H i) x w = 1 := congrFun hw i
    rw [show H i = fun _ => 0 from funext hi] at h
    unfold mvfderiv at h
    rw [mfderiv_const] at h
    exact zero_ne_one h
  obtain ⟨u,v,he,hne⟩ := Function.not_injective_iff.mp hn
  have hz : L (u - v) = 0 := by rw [map_sub,he,sub_self]
  exact ⟨u-v,sub_ne_zero.mpr hne,fun j => congrFun hz j⟩

/-- Strict convexity defeats every holomorphic transverse penalty,
including those whose defining equations lose rank. -/
theorem no_max (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (ho : IsOpen U) (hx : x ∈ U)
    (hf : ContMDiffAt IR Iℝ ∞ f x)
    (hpos : ∀ w : TangentSpace IR x, w ≠ 0 → 0 < D.hessian f x w w)
    (hF : MDifferentiableOn IC 𝓘(ℂ,ℂ) F U)
    {H : Fin n → X → ℂ} (hH : ∀ j, MDifferentiableOn IC 𝓘(ℂ,ℂ) (H j) U)
    (i : Fin n) (hi : ∀ y, H i y = 0) (a : ℝ) :
    ¬ IsLocalMax (fun y => f y + ((-1:ℝ) * (F y).re + a * ∑ j, ‖H j y‖^2)) x := by
  intro hmax
  obtain ⟨w,hw,hw'⟩ := kernel hdim H i hi x
  let u := fun y => (-1:ℝ) * (F y).re + a * ∑ j, ‖H j y‖^2
  have hu : Null K w u := ((null_parts K ha ho hF hx w).1.scale (-1)).add
    ((null_sum Finset.univ (p:=fun j y => ‖H j y‖^2) (fun j =>
      null_norm_sq K ha ho (hH j) hx w (hw' j))).scale a)
  have hh (v : TangentSpace IR x) : D.hessian f x v v + D.hessian u x v v ≤ 0 := by
    rw [← hessian_add D hf hu.1]
    exact D.hessian_nonpos_of_isLocalMax_contMDiffAt
      ((hf.add hu.1).of_le (by norm_cast)) hmax v
  have hne : K.J x w ≠ 0 := by
    intro he
    have h := K.sq x w
    simp [he,hw] at h
  linarith [hh w,hh (K.J x w),hpos w hw,hpos _ hne,hu.2]

end KahlerRigidity.RealInverse
