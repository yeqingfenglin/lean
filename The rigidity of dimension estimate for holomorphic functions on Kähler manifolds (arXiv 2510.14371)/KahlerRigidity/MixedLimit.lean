import KahlerRigidity.CheegerColding.ComplexDirections
import KahlerRigidity.CheegerColding.Difference
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Common complex directions for polynomial limits

For a real isometric embedding into a Hermitian space the orthogonal
compression of multiplication by i need not be a complex structure on
the whole plane. On its maximal complex subspace the compression is
exact. The differential equations on any neighborhood of zero therefore
give entire slices in one common orthogonal coordinate system.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open Set Filter Metric MvPolynomial
open scoped Topology InnerProductSpace

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {k n a b : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "Pₖ" => MvPolynomial (Fin k) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ

/-- A polynomial restricted to the real locus is real analytic. -/
theorem analytic_realEval (P : Pₖ) :
    AnalyticOnNhd ℝ (fun x : E => realEval x P) univ :=
  fun x _ => AnalyticAt.aeval_mvPolynomial
    (f := fun y : E => fun i => (y i : ℂ))
    (fun i => (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).analyticAt x) P

/-- The linear operator obtained by projecting the rotated columns
back onto their real span. -/
def compression (S : E →ₗᵢ[ℝ] H) : E →ₗ[ℝ] E where
  toFun v := ∑ j, ⟪Complex.I • S v, S (e j)⟫_ℝ • e j
  map_add' x y := by simp [smul_add, inner_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm Complex.I, real_inner_smul_left, mul_smul]

theorem compression_exact (S : E →ₗᵢ[ℝ] H) {v w : E}
    (h : S w = Complex.I • S v) : compression S v = w := by
  change (∑ j, ⟪Complex.I • S v, S (e j)⟫_ℝ • e j) = w
  rw [← h]
  simp_rw [S.inner_map_map]
  exact (Finset.sum_congr rfl (fun j _ => congrArg (fun r : ℝ => r • e j)
      (real_inner_comm (e j) w))).trans ((e).sum_repr' w)

/-- The compressed Cauchy–Riemann equation is required only locally. -/
def LocalCR (S : E →ₗᵢ[ℝ] H) (P : Pₖ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : E), ∀ v : E,
    fderiv ℝ (fun y => realEval y P) x (compression S v) =
      Complex.I * fderiv ℝ (fun y => realEval y P) x v

theorem LocalCR.global {S : E →ₗᵢ[ℝ] H} {P : Pₖ} (h : LocalCR S P) (x v : E) :
    fderiv ℝ (fun y => realEval y P) x (compression S v) =
      Complex.I * fderiv ℝ (fun y => realEval y P) x v := by
  let F := fun y : E => realEval y P
  have hD (w : E) : AnalyticOnNhd ℝ (fun y => fderiv ℝ F y w) univ := by
    intro y hy
    let L : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
    exact (L.analyticAt _).comp ((analytic_realEval P y hy).fderiv)
  have hi : AnalyticOnNhd ℝ (fun y => Complex.I * fderiv ℝ F y v) univ :=
    fun y hy => analyticAt_const.mul (hD v y hy)
  exact congrFun ((hD _).eq_of_eventuallyEq hi (h.mono fun _ hx => hx v)) x

/-- The slice is an affine isometry with a fixed linear part. -/
def axis (a b : ℕ) : EuclideanSpace ℂ (Fin a) →L[ℝ] SplitSpace a b :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin a))
    (EuclideanSpace ℝ (Fin b))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

/-- Holomorphicity along all parallel copies of the selected complex factor. -/
def EntireSlices (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (P : Pₖ) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin b),
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin a) =>
      realEval (T (WithLp.toLp 2 (z,y))) P)

private theorem complex_differentiable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F : A → ℂ} {z : A} (hf : DifferentiableAt ℝ F z)
    (h : ∀ v : A, fderiv ℝ F z (Complex.I • v) = Complex.I * fderiv ℝ F z v) :
    DifferentiableAt ℂ F z := by
  let L : A →L[ℝ] ℂ := fderiv ℝ F z
  have hL (t : ℂ) (v : A) : L (t • v) = t • L v := by
    have hI : L (Complex.I • v) = Complex.I • L v := h v
    rw [← Complex.re_add_im t, add_smul, add_smul, mul_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
      map_add, map_smul, map_smul, hI]
  let M : A →L[ℂ] ℂ :=
    { toFun := L
      map_add' := map_add L
      map_smul' := hL
      cont := L.continuous }
  exact (differentiableAt_iff_restrictScalars ℝ hf).mpr ⟨M, rfl⟩

theorem LocalCR.entire {S : E →ₗᵢ[ℝ] H} {P : Pₖ} (h : LocalCR S P)
    (T : SplitSpace a b ≃ₗᵢ[ℝ] E)
    (hT : ∀ v, S (T (axis a b (Complex.I • v))) = Complex.I • S (T (axis a b v))) :
    EntireSlices T P := by
  intro y z
  let L := T.toContinuousLinearEquiv.toContinuousLinearMap.comp (axis a b)
  let G := fun v : EuclideanSpace ℂ (Fin a) => T (WithLp.toLp 2 (v,y))
  have hd : HasFDerivAt G L z := by
    have he : G = fun w => L w + T (WithLp.toLp 2 (0,y)) := by
      funext w
      change T (WithLp.toLp 2 (w,y)) =
        T (WithLp.toLp 2 (w,0)) + T (WithLp.toLp 2 (0,y))
      rw [← map_add]
      simp [← WithLp.toLp_add]
    rw [he]
    exact L.hasFDerivAt.add_const _
  have hf := ((analytic_realEval P (G z) (mem_univ _)).differentiableAt.hasFDerivAt.comp z hd)
  apply complex_differentiable hf.differentiableAt
  intro v
  rw [hf.fderiv]
  change fderiv ℝ (fun x => realEval x P) (G z) (L (Complex.I • v)) =
    Complex.I * fderiv ℝ (fun x => realEval x P) (G z) (L v)
  have he : compression S (L v) = L (Complex.I • v) := compression_exact S (hT v)
  rw [← he]
  exact h.global _ _

/-- An orthogonal chart in which the first factor is invariant under
the ambient complex structure. -/
theorem adapted_coordinates (S : E →ₗᵢ[ℝ] H) (hk : n+1 ≤ k) (hc : k < 2*n) :
    ∃ T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] E,
      ∀ v, S (T (axis (k-n) (2*n-k) (Complex.I • v))) =
        Complex.I • S (T (axis (k-n) (2*n-k) v)) := by
  let W := LinearMap.range S.toLinearMap
  have hd : Module.finrank ℝ W = k := by
    rw [← S.equivRange.toLinearEquiv.finrank_eq]
    simp
  have hn : Module.finrank ℂ H = n := by simp
  obtain ⟨T,hT⟩ := exists_adapted_isometry W (a := k-n) (b := 2*n-k)
    (by simpa only [hd,hn] using complexPart_finrank_lower W) (by omega)
  let U := T.trans S.equivRange.symm
  refine ⟨U,?_⟩
  intro v
  have hU (z) : S (U z) = (T z : H) :=
    congrArg Subtype.val (S.equivRange.apply_symm_apply (T z))
  rw [hU,hU]
  exact hT Complex.I v

/-- One orthogonal coordinate system works for every polynomial satisfying
the same compressed equations. -/
theorem common_coordinates (S : E →ₗᵢ[ℝ] H) (hk : n+1 ≤ k) (hc : k < 2*n) :
    ∃ T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] E,
      ∀ P : Pₖ, LocalCR S P → EntireSlices T P := by
  obtain ⟨T,hT⟩ := adapted_coordinates S hk hc
  exact ⟨T,fun P hp => hp.entire T hT⟩

end KahlerRigidity.CheegerColding.MixedLimit
