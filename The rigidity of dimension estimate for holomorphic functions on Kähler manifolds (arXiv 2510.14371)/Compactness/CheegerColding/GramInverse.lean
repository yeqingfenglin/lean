import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Inverting an almost orthonormal family

Test the linear combination against the vector whose coefficient is
largest. A bound on the total absolute Gram error gives uniform
bounds on the coefficients in the inverse basis.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  {v : Fin (n+1) → V}

def gramError (v : Fin (n+1) → V) : ℝ :=
  ∑ j, ∑ i, |inner ℝ (v i) (v j) - if i = j then 1 else 0|

theorem gramError_nonneg (v : Fin (n+1) → V) : 0 ≤ gramError v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gram_coefficient_bound (hv : gramError v ≤ 1/2) {M : ℝ} (hm : ∀ i, ‖v i‖ ≤ M)
    (c : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    |c i| ≤ 2 * ‖∑ j, c j • v j‖ * M := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |c j|) Finset.univ_nonempty
  let w := ∑ r, c r • v r
  have he : inner ℝ w (v j) - c j =
      ∑ r, c r * (inner ℝ (v r) (v j) - if r = j then 1 else 0) := by
    unfold w
    simp only [sum_inner,real_inner_smul_left,mul_sub,Finset.sum_sub_distrib]
    simp
  have hb : |inner ℝ w (v j) - c j| ≤ |c j| * (1/2) := by
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hh : ∑ i, |inner ℝ (v i) (v j) - if i = j then 1 else 0| ≤ 1/2 :=
      (Finset.single_le_sum (f := fun k => ∑ i, |inner ℝ (v i) (v k) - if i = k then 1 else 0|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans hv
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (abs_nonneg (c j)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hj r hr) (abs_nonneg _)
  have hc := (abs_real_inner_le_norm w (v j)).trans
    (mul_le_mul_of_nonneg_left (hm j) (norm_nonneg w))
  have hd : |c j| ≤ |inner ℝ w (v j) - c j| + |inner ℝ w (v j)| := by
    simpa only [sub_sub_cancel_left,abs_neg] using
      abs_sub (inner ℝ w (v j) - c j) (inner ℝ w (v j))
  apply (hj i (Finset.mem_univ _)).trans
  change |c j| ≤ 2 * ‖w‖ * M
  linarith only [hb,hc,hd]

theorem gram_independent (hv : gramError v ≤ 1/2) {M : ℝ} (hm : ∀ i, ‖v i‖ ≤ M) :
    LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hh := gram_coefficient_bound hv hm c i
  rw [hc,norm_zero,mul_zero,zero_mul] at hh
  exact abs_nonpos_iff.mp hh

theorem gram_unit_coefficients (hd : Module.finrank ℝ V = n+1)
    (hv : gramError v ≤ 1/2) {M : ℝ} (hm : ∀ i, ‖v i‖ ≤ M) {w : V} (hw : ‖w‖ = 1) :
    ∃ c : Fin (n+1) → ℝ, (∑ j, c j • v j) = w ∧ ∀ i, |c i| ≤ 2*M := by
  have hcard : Fintype.card (Fin (n+1)) = Module.finrank ℝ V := (Fintype.card_fin _).trans hd.symm
  let b := basisOfLinearIndependentOfCardEqFinrank (gram_independent hv hm) hcard
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c : Fin (n+1) → ℝ := b.repr w
  have he : ∑ j, c j • v j = w := by rw [← hb]; exact b.sum_repr w
  refine ⟨c,he,fun i => ?_⟩
  simpa only [he,hw,mul_one] using gram_coefficient_bound hv hm c i

end CheegerColding
