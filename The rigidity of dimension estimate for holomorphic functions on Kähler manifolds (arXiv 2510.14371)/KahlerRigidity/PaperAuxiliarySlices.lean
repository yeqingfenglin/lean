import KahlerRigidity.MixedLaplacian
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Conjugate.Variation.Energy

/-!
# Polynomial slices in the definition of the mixed space

Identify the analytic Laplacian on each real slice with the evaluation
of the polynomial Laplacian in the real variables. This supplies both
directions of the membership criterion.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff

namespace KahlerRigidity

namespace PaperMixed
open InnerProductSpace CheegerColding.MixedLimit
open scoped Laplacian

variable {p q d : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "Q" => MvPolynomial (Fin p ⊕ Fin q) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin q) ℝ

/-- The coordinates on the mixed locus. -/
def coords (z : V) (y : Y) : Fin p ⊕ Fin q → ℂ :=
  Sum.elim (fun i => z i) (fun j => (y j : ℂ))

theorem coords_axis (z : V) (x : Y) (i : Fin q) (t : ℝ) :
    coords z (x + t • e i) = KahlerRigidity.axis (coords z x) (.inr i) 1 t := by
  funext j
  cases j with
  | inl k => simp [coords,KahlerRigidity.axis]
  | inr k =>
    by_cases h : k = i
    · subst k; simp [coords,KahlerRigidity.axis]
    · simp [coords,KahlerRigidity.axis,h]

theorem analytic_slice (P : Q) (z : V) :
    AnalyticOnNhd ℝ (fun x : Y => mixedEval z x P) univ := by
  intro x _
  apply AnalyticAt.aeval_mvPolynomial (f := coords z)
  intro i
  cases i with
  | inl j => exact analyticAt_const
  | inr j => exact (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).analyticAt x

open private along_real_axis from KahlerRigidity.MixedLaplacian

private theorem lap_axes {σ : Type*} [DecidableEq σ] {ι : Fin q ↪ σ} {z : Y → σ → ℂ}
    (hz : ∀ (x : Y) (i : Fin q) (t : ℝ),
      z (x + t • e i) = KahlerRigidity.axis (z x) (ι i) 1 t)
    (P : MvPolynomial σ ℂ) (hF : ContDiff ℝ 2 (fun y => eval (z y) P)) (x : Y) :
    Δ (fun y => eval (z y) P) x = eval (z x) (lap (Finset.univ.map ι) P) := by
  let F := fun y => eval (z y) P
  have hd := (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F e,lap,Finset.sum_map,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have he : (fun y => eval (z y) (pderiv (ι i) P)) = fun y => fderiv ℝ F y (e i) :=
    funext fun y => (along_real_axis hz P y i (hF.differentiable (by norm_num) y)).symm
  have hd' : DifferentiableAt ℝ (fun y => eval (z y) (pderiv (ι i) P)) x := by
    rw [he]
    exact (hd x).clm_apply (differentiableAt_const _)
  rw [← along_real_axis hz (pderiv (ι i) P) x i hd',he,
    fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp [F]

theorem eval_coords (P : Q) (z : V) (x : Y) : mixedEval z x P = eval (coords z x) P := rfl

theorem lap_slice (P : Q) (z : V) (x : Y) :
    Δ (fun y : Y => mixedEval z y P) x = mixedEval z x (lap (realVariables p q) P) := by
  have h : ContDiff ℝ 2 (fun y : Y => mixedEval z y P) := (analytic_slice P z).contDiff
  simp_rw [eval_coords] at h ⊢
  exact lap_axes (ι:=Function.Embedding.inr) (coords_axis z) P h x

theorem harmonic_iff (P : Q) :
    (∀ z : V, HarmonicOnNhd (fun y : Y => mixedEval z y P) univ) ↔
      lap (realVariables p q) P = 0 := by
  refine ⟨lap_of_mixed_harmonic P,fun h z x _ => ?_⟩
  refine ⟨(analytic_slice P z).contDiff.contDiffAt,Eventually.of_forall fun y => ?_⟩
  rw [lap_slice,h,map_zero]
  rfl

end PaperMixed

end KahlerRigidity
