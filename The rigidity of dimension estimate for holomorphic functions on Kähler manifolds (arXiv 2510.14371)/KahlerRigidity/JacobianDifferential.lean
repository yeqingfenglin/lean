import KahlerRigidity.ContactGradient
import PoincareLib.Analysis.Matrix.Determinant

/-!
# Jacobi's formula for a matrix field on a manifold

We use the ordinary real matrix of a moving frame. Both logarithmic
differentiation and the trace of a product with the inverse are evaluated
on a single tangent vector at a time.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : X}
open scoped Matrix.Norms.Operator Matrix
local notation "Mat" => Matrix ι ι ℝ

def entry (i j : ι) : Mat →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

def tr : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap

omit [IsManifold (𝓡 m) ∞ X] [DecidableEq ι] in
theorem smooth_matrix {G : X → Mat} (h : ∀ i j, ContMDiffAt Iᵣ R ∞ (fun y => G y i j) x) :
    ContMDiffAt Iᵣ 𝓘(ℝ, Mat) ∞ G x := by
  let L : (ι → ι → ℝ) →L[ℝ] Mat := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact L.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.mpr fun i => contMDiffAt_pi_space.mpr (h i))

omit [IsManifold (𝓡 m) ∞ X] [DecidableEq ι] in
theorem matrix_entry {G : X → Mat} (h : MDifferentiableAt Iᵣ 𝓘(ℝ, Mat) G x)
    (i j : ι) (v : TX x) :
    (mvfderiv Iᵣ G x v) i j = mvfderiv Iᵣ (fun y => G y i j) x v := by
  change entry i j (mvfderiv Iᵣ G x v) = mvfderiv Iᵣ ((entry i j) ∘ G) x v
  rw [mvfderiv_comp x (entry i j).differentiableAt.mdifferentiableAt h]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

theorem det_smooth : ContDiff ℝ ∞ (fun G : Mat => G.det) := by
  let T : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    { toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
      cont := continuous_id.matrix_det }
  have h : ContDiff ℝ ∞ (fun G : Mat => fun i j => G i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (entry i j).contDiff
  exact T.contDiff.comp h

omit [IsManifold (𝓡 m) ∞ X] in
theorem mvf_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {h : E → F} (hf : MDifferentiableAt Iᵣ 𝓘(ℝ,E) f x)
    (hh : DifferentiableAt ℝ h (f x)) (v : TX x) :
    mvfderiv Iᵣ (h ∘ f) x v = fderiv ℝ h (f x) (mvfderiv Iᵣ f x v) := by
  unfold mvfderiv
  rw [mfderiv_comp x hh.mdifferentiableAt hf, mfderiv_eq_fderiv]
  rfl

omit [IsManifold (𝓡 m) ∞ X] in
theorem det_derivative {G : X → Mat} (h : MDifferentiableAt Iᵣ 𝓘(ℝ,Mat) G x)
    (hu : IsUnit (G x).det) (v : TX x) :
    mvfderiv Iᵣ (fun y => Real.log (G y).det) x v =
      Matrix.trace ((G x)⁻¹ * mvfderiv Iᵣ G x v) := by
  have hd : DifferentiableAt ℝ (fun a : Mat => a.det) (G x) :=
    det_smooth.differentiable (by simp) _
  have he (i j : ι) : DifferentiableAt ℝ (fun a : Mat => a i j) (G x) :=
    (entry i j).differentiableAt
  have he' : Matrix.of (fun i j =>
      fderiv ℝ (fun a : Mat => a i j) (G x) (mvfderiv Iᵣ G x v)) = mvfderiv Iᵣ G x v := by
    ext i j
    change fderiv ℝ (entry i j) _ _ = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  refine (mvf_comp h (hd.log hu.ne_zero) v).trans ?_
  rw [(hd.hasFDerivAt.log hu.ne_zero).fderiv, smul_apply,
    Poincare.Matrix.fderiv_det (G := fun a : Mat => a) he hu, he', smul_eq_mul]
  exact inv_mul_cancel_left₀ hu.ne_zero _

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
