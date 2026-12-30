import KahlerRigidity.JacobianDifferential

/-!
# The derivative of the trace pairing with a matrix inverse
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

omit [IsManifold (𝓡 m) ∞ X] in
theorem trace_derivative {G H : X → Mat} (hg : MDifferentiableAt Iᵣ 𝓘(ℝ,Mat) G x)
    (hh : MDifferentiableAt Iᵣ 𝓘(ℝ,Mat) H x) (hu : IsUnit (G x).det) (v : TX x) :
    mvfderiv Iᵣ (fun y => Matrix.trace (H y * (G y)⁻¹)) x v =
      Matrix.trace (mvfderiv Iᵣ H x v * (G x)⁻¹ -
        H x * ((G x)⁻¹ * mvfderiv Iᵣ G x v * (G x)⁻¹)) := by
  have hg' := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) hg'.unit
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (H x,G x))).mul'
    (hd.comp (H x,G x) hasFDerivAt_snd)
  let L : Mat →L[ℝ] ℝ := tr
  have hc := L.hasFDerivAt.comp (H x,G x) h
  have ht := mvf_comp (hh.prodMk_space hg) hc.differentiableAt v
  rw [hc.fderiv] at ht
  have hpair : mvfderiv Iᵣ (fun y => (H y,G y)) x v =
      (mvfderiv Iᵣ H x v,mvfderiv Iᵣ G x v) := by
    have h₁ := mvf_comp (hh.prodMk_space hg) (hasFDerivAt_fst (𝕜 := ℝ)).differentiableAt v
    have h₂ := mvf_comp (hh.prodMk_space hg) (hasFDerivAt_snd (𝕜 := ℝ)).differentiableAt v
    rw [hasFDerivAt_fst.fderiv] at h₁
    rw [hasFDerivAt_snd.fderiv] at h₂
    exact Prod.ext h₁.symm h₂.symm
  rw [hpair] at ht
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  refine ht.trans ?_
  change Matrix.trace (H x * -((↑hg'.unit⁻¹ : Mat) * mvfderiv Iᵣ G x v *
      (↑hg'.unit⁻¹ : Mat)) + mvfderiv Iᵣ H x v * Ring.inverse (G x)) = _
  have hi : Ring.inverse (G x) = (↑hg'.unit⁻¹ : Mat) := Ring.inverse_unit hg'.unit
  rw [hi, mul_neg, add_comm, sub_eq_add_neg]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
