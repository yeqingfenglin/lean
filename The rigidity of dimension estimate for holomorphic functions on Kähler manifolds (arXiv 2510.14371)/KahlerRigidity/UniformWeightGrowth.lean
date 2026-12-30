import KahlerRigidity.UniformWeight
import KahlerRigidity.Growth

/-!
# Smooth approximations of weights singular along a fiber

The background term gives a uniform lower bound for the Levi form
in the directions controlled by the tuple. The second term produces
a pole of arbitrary order along a selected fiber. The upper bound
on the exponential is polynomial, independent of the smoothing scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "E" => Fin n → ℂ


def shift (F : X → E) (a : E) (x : X) : E := F x - a

def potential (F : X → E) (b : ℕ) (ε : ℝ) (x : X) : ℝ :=
  weight F 1 x + (b:ℝ) * weight F ε x

theorem shift_holomorphic {F : X → E} (hf : HolomorphicTuple K F) (a : E) :
    HolomorphicTuple K (shift F a) := by
  intro j
  let f := fun y => F y j
  refine ⟨(hf j).1.sub contMDiff_const,fun y v => ?_⟩
  have h : mvfderiv Iᵣ (fun z => shift F a z j) y = mvfderiv Iᵣ f y := by
    change mvfderiv Iᵣ (fun z => f z - a j) y = mvfderiv Iᵣ f y
    rw [mvfderiv_fun_sub (((hf j).1 y).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
  rw [h]
  exact (hf j).2 y v

theorem column_shift {F : X → E} (hf : HolomorphicTuple K F)
    (a : E) (x : X) (v : TangentSpace Iᵣ x) :
    column (shift F a) x v = column F x v := by
  funext j
  change mvfderiv Iᵣ (fun y => F y j - a j) x v = _
  rw [mvfderiv_fun_sub (((hf j).1 x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mvfderiv_const,sub_zero]
  rfl

theorem potential_smooth {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    (b : ℕ) : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (potential F b ε) :=
  (weight_smooth K hf zero_lt_one).add (contMDiff_const.mul (weight_smooth K hf hε))

theorem potential_lower {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    (b : ℕ) (x : X) (v : TangentSpace Iᵣ x) :
    4 * squareSum (column F x v) ≤
      (1+squareSum (F x))^2 * K.planeTrace (potential F b ε) x v := by
  have h₀ := weight_smooth K hf zero_lt_one
  have h₁ := weight_smooth K hf hε
  have he : K.planeTrace (potential F b ε) x v =
      K.planeTrace (weight F 1) x v + (b : ℝ) * K.planeTrace (weight F ε) x v := by
    have hmul : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => (b:ℝ) * weight F ε y) := contMDiff_const.mul h₁
    unfold potential planeTrace
    rw [D.hessian_add h₀ hmul,D.hessian_add h₀ hmul,
      D.hessian_const_mul,D.hessian_const_mul]
    ring
  rw [he]
  have h := weight_bound K hf zero_lt_one x v
  rw [mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (weight_psh K hf hε x v))) (sq_nonneg _))

theorem potential_psh {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    (b : ℕ) (x : X) (v : TangentSpace Iᵣ x) :
    0 ≤ K.planeTrace (potential F b ε) x v :=
  nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (squareSum_nonneg _)).trans (potential_lower K hf hε b x v))
    (sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (squareSum_nonneg _)))

theorem potential_strict {F : X → E} (hf : HolomorphicTuple K F) {ε : ℝ} (hε : 0 < ε)
    (b : ℕ) {x : X} {v : TangentSpace Iᵣ x} (hv : column F x v ≠ 0) :
    0 < K.planeTrace (potential F b ε) x v :=
  pos_of_mul_pos_right
    ((mul_pos (by positivity) (squareSum_pos hv)).trans_le (potential_lower K hf hε b x v))
    (sq_nonneg _)

section Growth
omit [IsManifold (𝓡 m) ∞ X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]

omit [MetricSpace X] in
theorem exp_potential (F : X → E) {ε : ℝ} (hε : 0 < ε) (b : ℕ) (x : X) :
    Real.exp (potential F b ε x) =
      (1 + squareSum (F x)) * (ε + squareSum (F x))^b := by
  simp only [potential,weight,Function.comp_apply,Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (add_pos_of_pos_of_nonneg hε (squareSum_nonneg _)),
    Real.exp_log (add_pos_of_pos_of_nonneg zero_lt_one (squareSum_nonneg _))]

theorem squareSum_growth {F : X → E} {p : X} {d : ℕ}
    (hf : ∀ j, HasGrowth p d (fun x => F x j)) (a : E) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, 1 + squareSum (shift F a x) ≤ M * (1 + dist p x)^(2*d) := by
  choose C hC h using hf
  refine ⟨1 + ∑ j, (C j + ‖a j‖)^2,by positivity,fun x => ?_⟩
  rw [add_mul,one_mul,Finset.sum_mul]
  have ht : 1 ≤ 1 + dist p x := le_add_of_nonneg_right dist_nonneg
  apply add_le_add (one_le_pow₀ ht)
  apply Finset.sum_le_sum
  intro j _
  have hb : ‖shift F a x j‖ ≤ (C j + ‖a j‖)*(1+dist p x)^d := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h j x)
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by rw [mul_pow,← pow_mul,mul_comm d])

theorem potential_growth {F : X → E} {p : X} {d : ℕ}
    (hf : ∀ j, HasGrowth p d (fun x => F x j)) (a : E) (b : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x,
      Real.exp (potential (shift F a) b ε x) ≤ M * (1+dist p x)^(2*d*(b+1)) := by
  obtain ⟨M,hM,h⟩ := squareSum_growth hf a
  refine ⟨M^(b+1),by positivity,fun ε hε hε' x => ?_⟩
  let s := squareSum (shift F a x)
  have hs : 0 ≤ s := squareSum_nonneg _
  rw [exp_potential _ hε,pow_mul _ (2*d),← mul_pow]
  apply le_trans _ (pow_le_pow_left₀ (add_nonneg zero_le_one hs) (h x) (b+1))
  rw [pow_succ']
  change (1+s) * (ε+s)^b ≤ _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg hε.le hs) (add_le_add_left hε' _) _) (by positivity)

end Growth

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
