import KahlerRigidity.ExampleCurvature
import KahlerRigidity.LiuRicci
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PoincareLib.Geometry.Riemannian.Metric.LocalExtension
import PoincareLib.Geometry.Riemannian.Curvature.Euclidean

/-!
# The product metric and its Levi-Civita connection in Proposition 5.1

Choose real linear coordinates on the complex product. The conformal
factor depends only on the first line. Koszul's identity determines the
connection on constant fields, and the flat factors do not contribute to
the curvature.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT
open scoped Manifold Bundle Topology ContDiff ComplexConjugate

namespace KahlerRigidity.ExampleMetric

namespace ProductGeometry

abbrev RealModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {σ : Type*} [Fintype σ]
    (e : RealModel n ≃L[ℝ] (Option σ → ℂ)) (lam : ℝ)

/-- Real scalar product on a single complex coordinate. -/
def pairing (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

theorem pairing_comm (u v : ℂ) : pairing u v = pairing v u := by
  unfold pairing
  ring

theorem pairing_self (v : ℂ) : pairing v v = ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rfl

theorem pairing_rotate (u v : ℂ) : pairing (Complex.I * u) (Complex.I * v) = pairing u v := by
  simp [pairing]
  ring

def component (i : Option σ) : RealModel n →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap

def coordinateForm (i : Option σ) : RealModel n →L[ℝ] RealModel n →L[ℝ] ℝ :=
  let R := Complex.reCLM.comp (component e i)
  let I := Complex.imCLM.comp (component e i)
  R.smulRight R + I.smulRight I

omit [Fintype σ] in
theorem coordinateForm_apply (i : Option σ) (u v : RealModel n) :
    coordinateForm e i u v = pairing (e u i) (e v i) := rfl

def factor (lam : ℝ) (z : ℂ) : ℝ := coefficient lam z.re z.im

theorem factor_pos (lam : ℝ) (z : ℂ) : 0 < factor lam z := coefficient_pos ..

theorem factor_smooth (lam : ℝ) : ContDiff ℝ ∞ (factor lam) :=
  (coefficient_smooth lam ∞).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)

/-- The real product metric in global linear coordinates. -/
def coefficients (x : RealModel n) : RealModel n →L[ℝ] RealModel n →L[ℝ] ℝ :=
  factor lam (e x none) • coordinateForm e none + ∑ i : σ, coordinateForm e (some i)

theorem coefficients_apply (x u v : RealModel n) :
    coefficients e lam x u v =
      factor lam (e x none) * pairing (e u none) (e v none) +
      ∑ i : σ, pairing (e u (some i)) (e v (some i)) := by
  simp only [coefficients,add_apply,smul_apply,
    sum_apply,coordinateForm_apply,smul_eq_mul]

theorem coefficients_smooth : ContDiff ℝ ∞ (coefficients e lam) := by
  have h : ContDiff ℝ ∞ (fun x => factor lam (e x none)) :=
    (factor_smooth lam).comp (component e none).contDiff
  refine contDiff_clm_apply_iff.mpr fun u => contDiff_clm_apply_iff.mpr fun v => ?_
  simp_rw [coefficients_apply]
  exact (h.mul contDiff_const).add contDiff_const

theorem coefficients_symm (x u v : RealModel n) :
    coefficients e lam x u v = coefficients e lam x v u := by
  rw [coefficients_apply,coefficients_apply,pairing_comm (e u none)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => pairing_comm ..)

theorem coefficients_sq (x u : RealModel n) :
    coefficients e lam x u u = productNormSq (productCoefficients lam) (e x) (e u) := by
  rw [coefficients_apply,productNormSq,Fintype.sum_option]
  simp [pairing_self,factor,productCoefficients,coefficient]

theorem coefficients_pos (x u : RealModel n) (hu : u ≠ 0) :
    0 < coefficients e lam x u u := by
  rw [coefficients_sq,productNormSq]
  have hp (i : Option σ) : 0 < productCoefficients lam i (e x i).re (e x i).im := by
    cases i <;> exact coefficient_pos ..
  have hv : ∃ i, e u i ≠ 0 := by
    by_contra! h
    exact hu (e.injective (by rw [map_zero]; exact funext h))
  obtain ⟨i,hi⟩ := hv
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hp i) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩

def metric : RiemannianMetric n (RealModel n) :=
  RiemannianMetric.ofEuclideanCoefficients (coefficients e lam)
    (coefficients_smooth e lam) (coefficients_symm e lam) (coefficients_pos e lam)

/-- The torsion-free, metric-compatible connection obtained by the
Euclidean construction of Levi-Civita data for this very metric. -/
def connection : LeviCivitaData (metric e lam) := (metric e lam).euclideanLeviCivitaData

/-- Embed a tangent vector to the conformal line, filling the flat
coordinates with zero. -/
def firstLine : ℂ →L[ℝ] RealModel n :=
  e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Option σ => i.elim (ContinuousLinearMap.id ℝ ℂ) (fun _ => 0))

omit [Fintype σ] in
@[simp] theorem firstLine_none (z : ℂ) : e (firstLine e z) none = z := by
  unfold firstLine
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  rfl

omit [Fintype σ] in
@[simp] theorem firstLine_some (z : ℂ) (i : σ) : e (firstLine e z) (some i) = 0 := by
  unfold firstLine
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]
  rfl

theorem inner_firstLine (x w : RealModel n) (z : ℂ) :
    (metric e lam).inner x (firstLine e z) w =
      factor lam (e x none) * pairing z (e w none) := by
  change coefficients e lam x (firstLine e z) w = _
  rw [coefficients_apply, firstLine_none]
  simp [pairing]

/-- Denominator in the logarithmic derivative of the conformal factor. -/
def rho (z : ℂ) : ℝ := 1 + (z.re^2 + z.im^2)

theorem rho_pos (z : ℂ) : 0 < rho z := by
  unfold rho
  positivity

omit [Fintype σ] in
theorem rho_deriv (x : RealModel n) :
    HasFDerivAt (fun y => rho (e y none))
      ((2:ℝ) • coordinateForm e none x) x := by
  have h := ((coordinateForm e none).hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  have hf : (fun y => rho (e y none)) =
      fun y => (1:ℝ) + coordinateForm e none y (id y) := by
    funext y
    simp only [rho, coordinateForm_apply, id_eq, pairing, pow_two]
  rw [hf]
  convert! h.const_add 1 using 1
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, id_eq, coordinateForm_apply,
    smul_eq_mul, pairing]
  ring

omit [Fintype σ] in
theorem factor_deriv (x : RealModel n) :
    HasFDerivAt (fun y => factor lam (e y none))
      ((2 * factor lam (e x none) * ((lam-1)/rho (e x none))) • coordinateForm e none x) x := by
  have h := (rho_deriv e x).rpow_const (p := lam-1) (Or.inl (rho_pos _).ne')
  change HasFDerivAt (fun y => rho (e y none) ^ (lam-1)) _ _
  convert! h using 1
  rw [smul_smul, Real.rpow_sub_one (rho_pos _).ne' (lam-1)]
  change (2 * (rho (e x none) ^ (lam-1)) * ((lam-1)/rho (e x none))) • _ = _
  congr 1
  ring

theorem inner_deriv (x u v w : RealModel n) :
    fderiv ℝ (fun y => (metric e lam).inner y v w) x u =
      2 * factor lam (e x none) * ((lam-1)/rho (e x none)) *
        pairing (e x none) (e u none) * pairing (e v none) (e w none) := by
  change fderiv ℝ (fun y => coefficients e lam y v w) x u = _
  simp_rw [coefficients_apply]
  have h := ((factor_deriv e lam x).mul_const (pairing (e v none) (e w none))).add_const
    (∑ i : σ, pairing (e v (some i)) (e w (some i)))
  rw [h.fderiv]
  simp only [smul_apply, smul_eq_mul, coordinateForm_apply]
  ring

def christoffel (lam : ℝ) (z u v : ℂ) : ℂ :=
  ((lam-1)/rho z) • (conj z * u * v)

theorem christoffel_pairing (lam : ℝ) (z u v w : ℂ) :
    pairing (christoffel lam z u v) w =
      (lam-1)/rho z * (pairing z u * pairing v w + pairing z v * pairing w u -
        pairing z w * pairing u v) := by
  simp [pairing, christoffel]
  ring

/-- The connection coefficient on constant real fields. This follows
from Koszul's identity for any Levi-Civita data of this metric. -/
theorem connection_const (D : LeviCivitaData (metric e lam)) (x u v : RealModel n) :
    D.euclideanConnection u v x =
      firstLine e (christoffel lam (e x none) (e u none) (e v none)) := by
  apply ((metric e lam).inner_isInvertible x).injective
  ext w
  have h := D.inner_connection_const x u v w
  rw [inner_deriv,inner_deriv,inner_deriv] at h
  rw [inner_firstLine,christoffel_pairing]
  unfold LeviCivitaData.euclideanConnection
  linarith only [h]

/-- Directional derivative of the conformal connection coefficient. -/
def christoffelDerivative (lam : ℝ) (z w u v : ℂ) : ℂ :=
  ((lam-1)/rho z) • (conj w * u * v) +
    ((lam-1) * (-(rho z ^ 2)⁻¹ * (2 * pairing z w))) • (conj z * u * v)

omit [Fintype σ] in
theorem firstLine_deriv (x w : RealModel n) (u v : ℂ) :
    fderiv ℝ (fun y => firstLine e (christoffel lam (e y none) u v)) x w =
      firstLine e (christoffelDerivative lam (e x none) (e w none) u v) := by
  let A := (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (component e none)
  have hA := ((A.hasFDerivAt (x := x)).mul_const u).mul_const v
  have hc := ((hasDerivAt_inv (rho_pos (e x none)).ne').comp_hasFDerivAt x
    (rho_deriv e x)).const_mul (lam-1)
  have h := (firstLine e).hasFDerivAt.comp x (hc.smul hA)
  unfold christoffel
  simp only [div_eq_mul_inv]
  have hw := congrArg (fun L : RealModel n →L[ℝ] RealModel n => L w) h.fderiv
  refine hw.trans ?_
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.smulRight_apply,coordinateForm_apply,Function.comp_apply,
    christoffelDerivative,div_eq_mul_inv]
  have hAw : A w = conj (e w none) := rfl
  have hAx : A x = conj (e x none) := rfl
  rw [hAw,hAx,show v * (u * conj (e w none)) = conj (e w none) * u * v by ring]

theorem connection_deriv (D : LeviCivitaData (metric e lam)) (x w u v : RealModel n) :
    fderiv ℝ (D.euclideanConnection u v) x w =
      firstLine e (christoffelDerivative lam (e x none) (e w none) (e u none) (e v none)) := by
  rw [show D.euclideanConnection u v =
      (fun y => firstLine e (christoffel lam (e y none) (e u none) (e v none))) from
    funext (fun y => connection_const e lam D y u v)]
  exact firstLine_deriv e lam x w _ _

theorem christoffel_commute (lam : ℝ) (z u v w : ℂ) :
    christoffel lam z u (christoffel lam z v w) =
      christoffel lam z v (christoffel lam z u w) := by
  simp only [christoffel,Complex.real_smul]
  ring

/-- Multiplication by the imaginary unit in the linear coordinates. -/
def rotation : RealModel n →L[ℝ] RealModel n :=
  e.symm.toContinuousLinearMap.comp (Complex.I • e.toContinuousLinearMap)

omit [Fintype σ] in
@[simp] theorem rotation_apply (v : RealModel n) (i : Option σ) :
    e (rotation e v) i = Complex.I * e v i := by
  change e (e.symm (Complex.I • e v)) i = _
  rw [e.apply_symm_apply]
  rfl

omit [Fintype σ] in
theorem rotation_sq (v : RealModel n) : rotation e (rotation e v) = -v := by
  apply e.injective
  funext i
  rw [rotation_apply,rotation_apply,← mul_assoc,Complex.I_mul_I,neg_one_mul,map_neg]
  rfl

omit [Fintype σ] in
theorem rotation_firstLine (z : ℂ) :
    rotation e (firstLine e z) = firstLine e (Complex.I * z) := by
  apply e.injective
  funext i
  cases i <;> simp

theorem rotation_isometry (x u v : RealModel n) :
    (metric e lam).inner x (rotation e u) (rotation e v) = (metric e lam).inner x u v := by
  change coefficients e lam x (rotation e u) (rotation e v) = coefficients e lam x u v
  simp only [coefficients_apply,rotation_apply,pairing_rotate]

theorem rotation_connection (D : LeviCivitaData (metric e lam)) (x u v : RealModel n) :
    D.euclideanConnection u (rotation e v) x = rotation e (D.euclideanConnection u v x) := by
  rw [connection_const,connection_const,rotation_firstLine,rotation_apply]
  congr 1
  simp only [christoffel,Complex.real_smul]
  ring

theorem rotation_parallel (D : LeviCivitaData (metric e lam))
    {V : RealModel n → RealModel n} {x : RealModel n} (h : DifferentiableAt ℝ V x)
    (w : RealModel n) :
    D.connection (fun y => rotation e (V y)) x w = rotation e (D.connection V x w) := by
  have hJ := (rotation e).hasFDerivAt.comp x h.hasFDerivAt
  change D.connection (rotation e ∘ V) x w = _
  rw [D.connection_eq_fderiv_add hJ.differentiableAt, D.connection_eq_fderiv_add h,
    hJ.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply, rotation_connection, map_add]

/-- An actual parallel orthogonal complex structure on the product. -/
def complexStructure (D : LeviCivitaData (metric e lam)) : Liu.ParallelComplexStructure D where
  J _ := rotation e
  sq _ := rotation_sq e
  isometry := rotation_isometry e lam
  smooth := by
    intro V x hV
    rw [Bundle.contMDiffAt_totalSpace] at hV ⊢
    refine ⟨contMDiffAt_id,?_⟩
    have h : ContDiffAt ℝ ∞ (fun y : RealModel n => (V y : RealModel n)) x := by
      apply contMDiffAt_iff_contDiffAt.mp
      simpa using hV.2
    have hJ := ((rotation e).contDiff.contDiffAt.comp x h).contMDiffAt
    simpa [Function.comp_def] using! hJ
  parallel := by
    intro V x hV w
    rw [Bundle.contMDiffAt_totalSpace] at hV
    have h : ContDiffAt ℝ ∞ (fun y : RealModel n => (V y : RealModel n)) x := by
      apply contMDiffAt_iff_contDiffAt.mp
      simpa using hV.2
    exact rotation_parallel e lam D (h.differentiableAt (by simp)) w

/-- The quadratic terms of the curvature commutator cancel, since the
two endomorphisms of the conformal line are complex multiplications. -/
theorem curvature (D : LeviCivitaData (metric e lam)) (x u v w : RealModel n) :
    D.curvature x u v w = firstLine e
      (christoffelDerivative lam (e x none) (e u none) (e v none) (e w none) -
       christoffelDerivative lam (e x none) (e v none) (e u none) (e w none)) := by
  rw [D.curvature_eq_euclideanConnection,connection_deriv,connection_deriv]
  simp only [connection_const,firstLine_none]
  rw [christoffel_commute lam _ (e u none) (e v none),map_sub,add_sub_add_right_eq_sub]

theorem derivative_rotate (lam : ℝ) (z u v : ℂ) :
    christoffelDerivative lam z u (Complex.I * u) (Complex.I * v) -
    christoffelDerivative lam z (Complex.I * u) u (Complex.I * v) =
      (2 * (1-lam) * ‖u‖^2 / rho z ^ 2) • v := by
  have h := (rho_pos z).ne'
  apply Complex.ext <;>
    simp only [christoffelDerivative, pairing, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, smul_eq_mul] <;>
    field_simp <;> unfold rho <;> ring

theorem curvature_rotate (D : LeviCivitaData (metric e lam)) (x u v : RealModel n) :
    D.curvature x u (rotation e u) (rotation e v) =
      firstLine e ((2 * (1-lam) * ‖e u none‖^2 / rho (e x none) ^ 2) • e v none) := by
  rw [curvature,rotation_apply,rotation_apply,derivative_rotate]

/-- The real four-tensor evaluated on the two complex lines is twice
the numerator computed with the complex-coordinate convention. -/
theorem bisectional_eq (D : LeviCivitaData (metric e lam)) (x u v : RealModel n) :
    D.curvatureTensor x u (rotation e u) v (rotation e v) =
      2 * productBisectional (productCoefficients lam) (e x) (e u) (e v) := by
  rw [LeviCivitaData.curvatureTensor,curvature_rotate,inner_firstLine,
    productBisectional_eq,lineCurvature_eq]
  have h (a : ℝ) (w : ℂ) : pairing (a • w) w = a * ‖w‖^2 := by
    rw [← pairing_self]
    simp [pairing]
    ring
  rw [h]
  unfold factor rho
  ring

theorem nonnegative (D : LeviCivitaData (metric e lam)) (hu : lam < 1) :
    (complexStructure e lam D).NonnegativeBisectional := by
  intro x u v
  change 0 ≤ D.curvatureTensor x u (rotation e u) v (rotation e v)
  rw [bisectional_eq]
  exact mul_nonneg (by norm_num) (productBisectional_nonneg hu _ _ _)

/-- The statement for the constructed connection, with no geometric
input beyond the linear coordinates and the parameter of the metric. -/
theorem product_nonnegative (hu : lam < 1) :
    (complexStructure e lam (connection e lam)).NonnegativeBisectional :=
  nonnegative e lam _ hu

/-- The required global linear coordinates exist in real dimension
twice the cardinality of the set of complex coordinates. -/
def coordinates (σ : Type*) [Fintype σ] :
    RealModel (2 * (Fintype.card σ + 1)) ≃L[ℝ] (Option σ → ℂ) := by
  have he : Module.finrank ℝ (RealModel (2 * (Fintype.card σ + 1))) =
      Module.finrank ℝ (Option σ → ℂ) := by
    simp [RealModel,Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  exact (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he).some.toContinuousLinearEquiv

/-- The concrete example has nonnegative bisectional curvature for
the actual connection of the product metric. -/
theorem example_nonnegative (σ : Type*) [Fintype σ] (hu : lam < 1) :
    (complexStructure (coordinates σ) lam
      (connection (coordinates σ) lam)).NonnegativeBisectional :=
  product_nonnegative _ _ hu

end ProductGeometry

end KahlerRigidity.ExampleMetric
