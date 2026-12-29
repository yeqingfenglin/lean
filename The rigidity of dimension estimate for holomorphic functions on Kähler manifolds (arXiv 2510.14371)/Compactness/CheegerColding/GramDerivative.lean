import CheegerColding.WeightedChain

/-!
# Controlling the derivative of the Gram field by the summed Hessian energy
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped InnerProductSpace

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {j : ℕ} {x : X} {u : Fin j → X → ℝ} {L : ℝ}

theorem component_hessian_bound (D : LeviCivitaData g) (hL : 0 ≤ L)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hl : ∀ i, g.tangentNorm x (D.gradient (u i) x) ≤ L) (i l k : Fin j) :
    |D.hessian (u l) x (D.gradient (u i) x) (D.gradient (u k) x)| ≤
      L^2 * (1+frameHessian D u x) := by
  have hs : hessianSq D (u l) x ≤ frameHessian D u x :=
    Finset.single_le_sum (f := fun b => hessianSq D (u b) x)
      (fun _ _ => hessianSq_nonneg _ _ _) (Finset.mem_univ l)
  have hh := sqrt_le_linear (δ := 1) zero_lt_one (hessianSq_nonneg _ _ _) hs
  rw [div_one] at hh
  have hn := frameHessian_nonneg D u x
  apply (mixed_hessian_bound D (hu l) _ _).trans
  have ht := mul_le_mul hh (hl i) (Real.sqrt_nonneg _) (by positivity)
  exact (mul_le_mul ht (hl k) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

theorem derivative_gram_bound (D : LeviCivitaData g) (hL : 0 ≤ L)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i))
    (hl : ∀ i, g.tangentNorm x (D.gradient (u i) x) ≤ L) (i : Fin j) (v : Fin j → ℝ) :
    ‖mvfderiv (𝓡 (m+1)) (fun y => (gramField D u y,v)) x (D.gradient (u i) x)‖ ≤
      2 * L^2 * (1+frameHessian D u x) := by
  let F (y : X) := (gramField D u y,v)
  have hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,GramArray j × (Fin j → ℝ)) ∞ F :=
    (gramField_smooth D hu).prodMk_space contMDiff_const
  have hn := frameHessian_nonneg D u x
  have hp : 0 ≤ 2 * L^2 * (1+frameHessian D u x) := by positivity
  rw [Prod.norm_def,max_le_iff]
  constructor
  · apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro l
    apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro k
    let p : GramArray j →L[ℝ] (Fin j → ℝ) := ContinuousLinearMap.proj l
    let q : (Fin j → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    let P := q ∘L p ∘L ContinuousLinearMap.fst ℝ (GramArray j) (Fin j → ℝ)
    change ‖P (mvfderiv (𝓡 (m+1)) F x (D.gradient (u i) x))‖ ≤ _
    rw [project_derivative hF P,Real.norm_eq_abs]
    change |mvfderiv (𝓡 (m+1)) (fun y => g.inner y (D.gradient (u l) y)
      (D.gradient (u k) y)) x (D.gradient (u i) x)| ≤ _
    rw [derivative_pairing D (hu l) (hu k)]
    exact (abs_add_le _ _).trans ((add_le_add (component_hessian_bound D hL hu hl i l k)
      (component_hessian_bound D hL hu hl i k l)).trans_eq (by ring))
  · apply (pi_norm_le_iff_of_nonneg hp).mpr
    intro k
    let q : (Fin j → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    let P := q ∘L ContinuousLinearMap.snd ℝ (GramArray j) (Fin j → ℝ)
    change ‖P (mvfderiv (𝓡 (m+1)) F x (D.gradient (u i) x))‖ ≤ _
    rw [project_derivative hF P]
    change ‖mvfderiv (𝓡 (m+1)) (fun _ : X => v k) x (D.gradient (u i) x)‖ ≤ _
    rw [mvfderiv_const,zero_apply,norm_zero]
    exact hp

end CheegerColding