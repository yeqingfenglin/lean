import Applications.ConePoleBasic
import KahlerRigidity.ContactTrace

/-!
# Additive differential bounds for local holomorphic coordinates

For S equal to a sum of squared moduli the inequality
2(a dS(v) + b dS(Jv)) ≤ (a²+b²) S + trᶜ Hess S(v)
is additive in S. It gives the sharp logarithmic Levi estimate by
choosing the two real parameters to be the derivatives of log S.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

variable {q x : X} {R A B L ε : ℝ} {u v S : X → ℝ}

/-- Bounds for one or several squared holomorphic coordinates. -/
structure Control (q : X) (R A : ℝ) (S : X → ℝ) : Prop where
  smooth : ContMDiff Iᵣ IR ∞ S
  nonneg : ∀ y, 0 ≤ S y
  value : ∀ y, dist q y ≤ R/10 → S y ≤ A*(dist q y/R)^2
  upper : ∀ y, dist q y ≤ R/4 → ∀ w, K.planeTrace S y w ≤ A/R^2 * g.inner y w w
  test : ∀ y, dist q y ≤ R/4 → ∀ w (a b : ℝ),
    2*(a * mvfderiv Iᵣ S y w + b * mvfderiv Iᵣ S y (K.J y w)) ≤
      (a^2+b^2)*S y + K.planeTrace S y w

variable {K}

theorem Control.add {U : X → ℝ} (h : Control K q R A S) (h' : Control K q R B U) :
    Control K q R (A+B) (fun y => S y + U y) := by
  refine ⟨h.smooth.add h'.smooth,fun y => add_nonneg (h.nonneg y) (h'.nonneg y),?_,?_,?_⟩
  · intro y hy
    rw [add_mul]
    exact add_le_add (h.value y hy) (h'.value y hy)
  · intro y hy w
    rw [K.planeTrace_add (Eventually.of_forall h.smooth) (Eventually.of_forall h'.smooth),
      add_div,add_mul]
    exact add_le_add (h.upper y hy w) (h'.upper y hy w)
  · intro y hy w a b
    rw [K.planeTrace_add (Eventually.of_forall h.smooth) (Eventually.of_forall h'.smooth),
      mvfderiv_fun_add ((h.smooth y).mdifferentiableAt (by simp))
        ((h'.smooth y).mdifferentiableAt (by simp)),add_apply,add_apply]
    linarith only [h.test y hy w a b,h'.test y hy w a b]

theorem zero_trace (K : ParallelComplexStructure D) (x : X) (w : T x) :
    K.planeTrace (fun _ => 0) x w = 0 := by
  have h : SmoothGerm (m+1) (fun _ => 0) x := Eventually.of_forall contMDiff_const
  simpa only [sub_self] using K.planeTrace_sub h h w

theorem control_sum {F : Fin N → X → ℝ} (h : ∀ j, Control K q R A (F j)) :
    Control K q R (N*A) (fun y => ∑ j, F j y) := by
  have he (s : Finset (Fin N)) :
      Control K q R (s.card*A) (fun y => ∑ j ∈ s, F j y) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
      have hz (x : X) (w : T x) : K.planeTrace (fun _ => 0) x w = 0 := by
        exact zero_trace K x w
      exact ⟨contMDiff_const,fun _ => le_rfl,fun _ _ => by simp,fun _ _ _ => by simp [hz],
        fun _ _ _ _ _ => by simp [hz,mvfderiv_const]⟩
    | @insert j s hj ih =>
      simp only [Finset.card_insert_of_notMem hj,Finset.sum_insert hj,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul]
      rw [add_comm]
      exact (h j).add ih
  simpa using he Finset.univ

private theorem derivative_bound (D : LeviCivitaData g)
    (h : g.tangentNorm x (D.gradient u x) ≤ L) (w : T x) :
    (mvfderiv Iᵣ u x w)^2 ≤ L^2 * g.inner x w w := by
  have hn : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (g.pos x w hw).le
  have hb := (D.abs_mvfderiv_le_gradient_norm u x w).trans
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  have ht := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,RiemannianMetric.tangentNorm,Real.sq_sqrt hn] at ht
  exact ht

/-- A real and imaginary pair yields the additive test by completing
two real squares, without any dimension-dependent Cauchy loss. -/
theorem control_pair
    (hu : ContMDiff Iᵣ IR ∞ u) (hv : ContMDiff Iᵣ IR ∞ v)
    (hval : ∀ y, dist q y ≤ R/10 → |u y| ≤ L*(dist q y/R) ∧ |v y| ≤ L*(dist q y/R))
    (hgrad : ∀ y, dist q y ≤ R/4 → g.tangentNorm y (D.gradient u y) ≤ L/R ∧
      g.tangentNorm y (D.gradient v y) ≤ L/R)
    (hcr : ∀ y, dist q y ≤ R/4 → ∀ w,
      mvfderiv Iᵣ u y (K.J y w) = -mvfderiv Iᵣ v y w)
    (htrace : ∀ y, dist q y ≤ R/4 → ∀ w, K.planeTrace u y w = 0 ∧ K.planeTrace v y w = 0) :
    Control K q R (8*L^2) (fun y => u y*u y + v y*v y) := by
  let U := fun y => u y*u y + v y*v y
  have h₁ : ContMDiff Iᵣ IR ∞ (fun y => u y*u y) := hu.mul hu
  have h₂ : ContMDiff Iᵣ IR ∞ (fun y => v y*v y) := hv.mul hv
  have hcr' (y : X) (hy : dist q y ≤ R/4) (w : T y) :
      mvfderiv Iᵣ v y (K.J y w) = mvfderiv Iᵣ u y w := by
    have h := hcr y hy (K.J y w)
    rw [K.sq,map_neg] at h
    exact neg_injective h.symm
  have he (y : X) (hy : dist q y ≤ R/4) (w : T y) :
      K.planeTrace U y w =
        4*((mvfderiv Iᵣ u y w)^2 + (mvfderiv Iᵣ v y w)^2) := by
    unfold U
    rw [K.planeTrace_add (Eventually.of_forall h₁) (Eventually.of_forall h₂),
      K.planeTrace_mul (Eventually.of_forall hu) (Eventually.of_forall hu),
      K.planeTrace_mul (Eventually.of_forall hv) (Eventually.of_forall hv),
      (htrace y hy w).1,(htrace y hy w).2,hcr y hy w,hcr' y hy w]
    ring
  have hd (y : X) (w : T y) : mvfderiv Iᵣ U y w =
      2*u y*mvfderiv Iᵣ u y w + 2*v y*mvfderiv Iᵣ v y w := by
    have ha := (hu y).mdifferentiableAt (by simp)
    have hb := (hv y).mdifferentiableAt (by simp)
    unfold U
    rw [mvfderiv_fun_add ((h₁ y).mdifferentiableAt (by simp))
      ((h₂ y).mdifferentiableAt (by simp)),mvfderiv_fun_mul ha ha,mvfderiv_fun_mul hb hb]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  refine ⟨h₁.add h₂,fun y => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),?_,?_,?_⟩
  · intro y hy
    have ha := pow_le_pow_left₀ (abs_nonneg _) (hval y hy).1 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hval y hy).2 2
    rw [sq_abs] at ha hb
    linarith only [ha,hb,sq_nonneg (L*(dist q y/R))]
  · intro y hy w
    change K.planeTrace U y w ≤ _
    rw [he y hy]
    have ha := derivative_bound D (hgrad y hy).1 w
    have hb := derivative_bound D (hgrad y hy).2 w
    rw [div_pow] at ha hb
    rw [mul_div_assoc]
    linarith only [ha,hb]
  · intro y hy w a b
    change 2*(a*mvfderiv Iᵣ U y w + b*mvfderiv Iᵣ U y (K.J y w)) ≤
      (a^2+b^2)*U y + K.planeTrace U y w
    rw [he y hy,hd,hd,hcr y hy,hcr' y hy]
    unfold U
    linarith only [sq_nonneg (a*u y+b*v y-2*mvfderiv Iᵣ u y w),
      sq_nonneg (a*v y-b*u y-2*mvfderiv Iᵣ v y w)]

end ConePole

end CheegerColding.ConePotential
