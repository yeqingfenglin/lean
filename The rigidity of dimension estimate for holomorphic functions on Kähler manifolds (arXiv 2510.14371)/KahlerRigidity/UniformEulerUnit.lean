import KahlerRigidity.UniformEulerProps
import KahlerRigidity.GrowthReconstruction

/-!
# Uniformity of a small correction on the unit ball

A fixed finite set of evaluations reconstructs every function in a
truncation. Applying this formula to the input and the output bounds the
operator norm by a finite sum of scalar coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

variable [ProperSpace X]

theorem small_unit (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f) {B : ℝ → filtered A p d} {w : ℝ → ℂ}
    (h : ∀ f : X → ℂ, ∀ x, Tendsto (fun R => w R * (B R).val f x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ f ∈ growthSpace A p d,
      ‖w R‖ * maxModulus p ((B R).val f) 1 ≤ ε * maxModulus p f 1 := by
  obtain ⟨k,z,F,hz,hF,hr⟩ := reconstruction hg ht hc p d
  let G := fun i x => F x i
  let C := fun R => ∑ j, ∑ i,
    ‖w R * (B R).val (G i) (z j)‖ * maxModulus p (G j) 1
  have ht₀ : Tendsto C atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun i _ =>
        (h (G i) (z j)).norm.mul_const (maxModulus p (G j) 1))
  filter_upwards [ht₀.eventually (gt_mem_nhds hε)] with R hR
  intro f hf
  let T := (B R).val
  have hTf := maps (B R).property f hf
  have hm := modulus_nonneg p (hc _ hf.1) zero_lt_one
  have hf' : f = ∑ i, f (z i) • G i := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact hr f hf x
  obtain ⟨x,hx,he⟩ := (maxModulus_spec p (hc _ hTf.1) zero_lt_one).1
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hR : C R ≤ ε) hm)
  change ‖w R‖ * maxModulus p (T f) 1 ≤ _
  rw [he,← norm_mul,hr _ hTf x,Finset.mul_sum]
  apply le_trans (norm_sum_le _ _)
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hh := (maxModulus_spec p (hc _ (hF j).1) zero_lt_one).2 x hx
  have hs : T f (z j) = ∑ i, f (z i) * T (G i) (z j) := by
    conv_lhs => rw [hf',map_sum]
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [hs,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  have hi := (maxModulus_spec p (hc _ hf.1) zero_lt_one).2 (z i) (hz i)
  rw [show w R * (f (z i) * T (G i) (z j) * F x j) =
    w R * T (G i) (z j) * F x j * f (z i) by ring,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) hi
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hh))

end KahlerRigidity.UniformEuler
