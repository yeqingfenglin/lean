import KahlerRigidity.ContactFields
import KahlerRigidity.ContactBianchiSymmetry
import KahlerRigidity.ContactBianchiLinear

/-! # Differentiating curvature in moving vector fields -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

theorem curvature_reg (D : LeviCivitaData g) {U V W Z : TM} {x : X}
    (hU : SmoothField U x) (hV : SmoothField V x) (hW : SmoothField W x) (hZ : SmoothField Z x) :
    SmoothGerm n (fun y => D.curvatureTensor y (U y) (V y) (W y) (Z y)) x := by
  let L : Fin 4 → ((y : X) → TX y) := ![U,V,W,Z]
  have hL (i : Fin 4) : SmoothField (L i) x := by
    fin_cases i
    · exact hU
    · exact hV
    · exact hW
    · exact hZ
  have he (y : X) : (fun i => L i y) = ![U y,V y,W y,Z y] := by
    funext i; fin_cases i <;> rfl
  have h : ∀ᶠ y in 𝓝 x, ∀ i, ContMDiffAt (𝓡 n) IT ∞ (T% (L i)) y := eventually_all.mpr hL
  filter_upwards [h] with y hy
  have ht := D.riemannEvaluation_isSmooth_manifold.contMDiffAt_apply (x := y) (X := L) hy
  simp only [he] at ht
  exact ht

theorem derivative_R (D : LeviCivitaData g) {U V W Z : TM} {x : X}
    (hU : SmoothField U x) (hV : SmoothField V x) (hW : SmoothField W x) (hZ : SmoothField Z x)
    (a : TX x) :
    mvfderiv (𝓡 n) (fun y => D.curvatureTensor y (U y) (V y) (W y) (Z y)) x a =
      dR D x a (U x) (V x) (W x) (Z x) +
      D.curvatureTensor x (D.connection U x a) (V x) (W x) (Z x) +
      D.curvatureTensor x (U x) (D.connection V x a) (W x) (Z x) +
      D.curvatureTensor x (U x) (V x) (D.connection W x a) (Z x) +
      D.curvatureTensor x (U x) (V x) (W x) (D.connection Z x a) := by
  let L : Fin 4 → ((y : X) → TX y) := ![U,V,W,Z]
  have hL (i : Fin 4) : SmoothField (L i) x := by
    fin_cases i
    · exact hU
    · exact hV
    · exact hW
    · exact hZ
  have he (y : X) : (fun i => L i y) = ![U y,V y,W y,Z y] := by
    funext i; fin_cases i <;> rfl
  have h := D.covariantTensorDerivative_on_fields D.riemannEvaluation_isSmooth_manifold L x
    (fun i => (hL i).self_of_nhds.mdifferentiableAt (by simp)) a
  have e0 : Function.update ![U x,V x,W x,Z x] (0 : Fin 4)
      (D.connection (L 0) x a) = ![D.connection U x a,V x,W x,Z x] := by
    funext j; fin_cases j <;> rfl
  have e1 : Function.update ![U x,V x,W x,Z x] (1 : Fin 4)
      (D.connection (L 1) x a) = ![U x,D.connection V x a,W x,Z x] := by
    funext j; fin_cases j <;> rfl
  have e2 : Function.update ![U x,V x,W x,Z x] (2 : Fin 4)
      (D.connection (L 2) x a) = ![U x,V x,D.connection W x a,Z x] := by
    funext j; fin_cases j <;> rfl
  have e3 : Function.update ![U x,V x,W x,Z x] (3 : Fin 4)
      (D.connection (L 3) x a) = ![U x,V x,W x,D.connection Z x a] := by
    funext j; fin_cases j <;> rfl
  simp only [he, Matrix.Fin.cons_vecCons, Fin.sum_univ_succ, Finset.sum_of_isEmpty, ← add_assoc, add_zero] at h
  change dR D x a (U x) (V x) (W x) (Z x) =
      mvfderiv (𝓡 n) (fun y => D.curvatureTensor y (U y) (V y) (W y) (Z y)) x a -
      (D.riemannEvaluation x (Function.update ![U x,V x,W x,Z x] (0 : Fin 4) (D.connection (L 0) x a)) +
       D.riemannEvaluation x (Function.update ![U x,V x,W x,Z x] (1 : Fin 4) (D.connection (L 1) x a)) +
       D.riemannEvaluation x (Function.update ![U x,V x,W x,Z x] (2 : Fin 4) (D.connection (L 2) x a)) +
       D.riemannEvaluation x (Function.update ![U x,V x,W x,Z x] (3 : Fin 4) (D.connection (L 3) x a))) at h
  rw [e0, e1, e2, e3] at h
  change dR D x a (U x) (V x) (W x) (Z x) =
      mvfderiv (𝓡 n) (fun y => D.curvatureTensor y (U y) (V y) (W y) (Z y)) x a -
      (D.curvatureTensor x (D.connection U x a) (V x) (W x) (Z x) +
       D.curvatureTensor x (U x) (D.connection V x a) (W x) (Z x) +
       D.curvatureTensor x (U x) (V x) (D.connection W x a) (Z x) +
       D.curvatureTensor x (U x) (V x) (W x) (D.connection Z x a)) at h
  linarith only [h]

theorem curvature_deriv_reg (D : LeviCivitaData g) {B U V W Z : TM} {x : X}
    (hB : SmoothField B x) (hU : SmoothField U x) (hV : SmoothField V x) (hW : SmoothField W x) (hZ : SmoothField Z x) :
    SmoothGerm n (fun y => dR D y (B y) (U y) (V y) (W y) (Z y)) x := by
  let L : Fin 5 → ((y : X) → TX y) := ![B,U,V,W,Z]
  have hL (i : Fin 5) : SmoothField (L i) x := by
    fin_cases i
    · exact hB
    · exact hU
    · exact hV
    · exact hW
    · exact hZ
  have he (y : X) : (fun i => L i y) = ![B y,U y,V y,W y,Z y] := by
    funext i; fin_cases i <;> rfl
  have h : ∀ᶠ y in 𝓝 x, ∀ i, ContMDiffAt (𝓡 n) IT ∞ (T% (L i)) y := eventually_all.mpr hL
  filter_upwards [h] with y hy
  have ht := (smooth_dR D).contMDiffAt_apply (x := y) (X := L) hy
  simp only [he] at ht
  exact ht

theorem derivative_dR (D : LeviCivitaData g) {B U V W Z : TM} {x : X}
    (hB : SmoothField B x) (hU : SmoothField U x) (hV : SmoothField V x) (hW : SmoothField W x) (hZ : SmoothField Z x)
    (a : TX x) :
    mvfderiv (𝓡 n) (fun y => dR D y (B y) (U y) (V y) (W y) (Z y)) x a =
      ddR D x a (B x) (U x) (V x) (W x) (Z x) +
      dR D x (D.connection B x a) (U x) (V x) (W x) (Z x) +
      dR D x (B x) (D.connection U x a) (V x) (W x) (Z x) +
      dR D x (B x) (U x) (D.connection V x a) (W x) (Z x) +
      dR D x (B x) (U x) (V x) (D.connection W x a) (Z x) +
      dR D x (B x) (U x) (V x) (W x) (D.connection Z x a) := by
  let L : Fin 5 → ((y : X) → TX y) := ![B,U,V,W,Z]
  have hL (i : Fin 5) : SmoothField (L i) x := by
    fin_cases i
    · exact hB
    · exact hU
    · exact hV
    · exact hW
    · exact hZ
  have he (y : X) : (fun i => L i y) = ![B y,U y,V y,W y,Z y] := by
    funext i; fin_cases i <;> rfl
  have h := D.covariantTensorDerivative_on_fields (smooth_dR D) L x
    (fun i => (hL i).self_of_nhds.mdifferentiableAt (by simp)) a
  have e0 : Function.update ![B x,U x,V x,W x,Z x] (0 : Fin 5)
      (D.connection (L 0) x a) = ![D.connection B x a,U x,V x,W x,Z x] := by
    funext j; fin_cases j <;> rfl
  have e1 : Function.update ![B x,U x,V x,W x,Z x] (1 : Fin 5)
      (D.connection (L 1) x a) = ![B x,D.connection U x a,V x,W x,Z x] := by
    funext j; fin_cases j <;> rfl
  have e2 : Function.update ![B x,U x,V x,W x,Z x] (2 : Fin 5)
      (D.connection (L 2) x a) = ![B x,U x,D.connection V x a,W x,Z x] := by
    funext j; fin_cases j <;> rfl
  have e3 : Function.update ![B x,U x,V x,W x,Z x] (3 : Fin 5)
      (D.connection (L 3) x a) = ![B x,U x,V x,D.connection W x a,Z x] := by
    funext j; fin_cases j <;> rfl
  have e4 : Function.update ![B x,U x,V x,W x,Z x] (4 : Fin 5)
      (D.connection (L 4) x a) = ![B x,U x,V x,W x,D.connection Z x a] := by
    funext j; fin_cases j <;> rfl
  simp only [he, Matrix.Fin.cons_vecCons, Fin.sum_univ_succ, Finset.sum_of_isEmpty, ← add_assoc, add_zero] at h
  change ddR D x a (B x) (U x) (V x) (W x) (Z x) =
      mvfderiv (𝓡 n) (fun y => dR D y (B y) (U y) (V y) (W y) (Z y)) x a -
      (D.covariantTensorDerivative D.riemannEvaluation x (Function.update ![B x,U x,V x,W x,Z x] (0 : Fin 5) (D.connection (L 0) x a)) +
       D.covariantTensorDerivative D.riemannEvaluation x (Function.update ![B x,U x,V x,W x,Z x] (1 : Fin 5) (D.connection (L 1) x a)) +
       D.covariantTensorDerivative D.riemannEvaluation x (Function.update ![B x,U x,V x,W x,Z x] (2 : Fin 5) (D.connection (L 2) x a)) +
       D.covariantTensorDerivative D.riemannEvaluation x (Function.update ![B x,U x,V x,W x,Z x] (3 : Fin 5) (D.connection (L 3) x a)) +
       D.covariantTensorDerivative D.riemannEvaluation x (Function.update ![B x,U x,V x,W x,Z x] (4 : Fin 5) (D.connection (L 4) x a))) at h
  rw [e0, e1, e2, e3, e4] at h
  change ddR D x a (B x) (U x) (V x) (W x) (Z x) =
      mvfderiv (𝓡 n) (fun y => dR D y (B y) (U y) (V y) (W y) (Z y)) x a -
      (dR D x (D.connection B x a) (U x) (V x) (W x) (Z x) +
       dR D x (B x) (D.connection U x a) (V x) (W x) (Z x) +
       dR D x (B x) (U x) (D.connection V x a) (W x) (Z x) +
       dR D x (B x) (U x) (V x) (D.connection W x a) (Z x) +
       dR D x (B x) (U x) (V x) (W x) (D.connection Z x a)) at h
  linarith only [h]

end KahlerRigidity.Liu.ParallelComplexStructure
