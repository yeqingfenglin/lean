import Applications.ConePoleProfile

/-!
# Lower Levi bounds through smooth logarithmic truncation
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


private theorem trace_comp {f : ℝ → ℝ}
    (hu : ContMDiff Iᵣ IR ∞ u) (hf : ContDiff ℝ ∞ f) (x : X) (w : T x) :
    K.planeTrace (f ∘ u) x w = deriv f (u x) * K.planeTrace u x w +
      deriv (deriv f) (u x) * ((mvfderiv Iᵣ u x w)^2 + (mvfderiv Iᵣ u x (K.J x w))^2) := by
  simp only [planeTrace,D.hessian_comp hu hf]
  ring

variable {K}

theorem raw_trace (h : Control K q R A S) (hε : 0 < ε)
    (hx : dist q x ≤ R/4) (w : T x) :
    let U := raw ε S
    0 ≤ K.planeTrace U x w ∧
    K.planeTrace S x w = (ε/4 + S x) * (K.planeTrace U x w +
      (mvfderiv Iᵣ U x w)^2 + (mvfderiv Iᵣ U x (K.J x w))^2) := by
  intro U
  have hu : ContMDiff Iᵣ IR ∞ U := raw_smooth h hε
  have hp (y : X) : 0 < ε/4 + S y :=
    add_pos_of_pos_of_nonneg (by positivity) (h.nonneg _)
  have he : Real.exp ∘ U = fun y => ε/4 + S y := funext fun y => Real.exp_log (hp y)
  have hval : Real.exp (U x) = ε/4 + S x := congrFun he x
  have hd (v : T x) : mvfderiv Iᵣ S x v = (ε/4 + S x) * mvfderiv Iᵣ U x v := by
    have hh : mvfderiv Iᵣ (Real.exp ∘ U) x v = mvfderiv Iᵣ S x v := by
      rw [he,mvfderiv_fun_add mdifferentiableAt_const
        ((h.smooth x).mdifferentiableAt (by simp)),add_apply,mvfderiv_const,zero_apply,zero_add]
    rw [← hh,← D.inner_gradient,D.gradient_comp ((hu x).mdifferentiableAt (by simp))
      Real.differentiableAt_exp,Real.deriv_exp,hval,map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
  have heq : K.planeTrace S x w = (ε/4 + S x) * (K.planeTrace U x w +
      (mvfderiv Iᵣ U x w)^2 + (mvfderiv Iᵣ U x (K.J x w))^2) := by
    have hz := trace_comp K hu Real.contDiff_exp x w
    rw [he,Real.deriv_exp,Real.deriv_exp,hval] at hz
    unfold planeTrace at hz ⊢
    rw [D.hessian_const_add_at (h.smooth x),D.hessian_const_add_at (h.smooth x)] at hz
    exact hz.trans (by ring)
  refine ⟨?_,heq⟩
  have ht := h.test x hx w (mvfderiv Iᵣ U x w) (mvfderiv Iᵣ U x (K.J x w))
  rw [hd,hd,heq] at ht
  apply nonneg_of_mul_nonneg_right _ (hp x)
  linarith only [ht,mul_nonneg hε.le
    (add_nonneg (sq_nonneg (mvfderiv Iᵣ U x w)) (sq_nonneg (mvfderiv Iᵣ U x (K.J x w))))]

theorem cap_trace (h : Control K q R A S) (hε : 0 < ε)
    {M C : ℝ} (hM : 0 < M)
    (hm : ∀ z ∈ Icc (Real.log (1/2)) 0, -M ≤ deriv cap z ∧ -M ≤ deriv (deriv cap) z)
    (hC : 0 ≤ C) (hA : 2*M*A ≤ C) (hx : dist q x ≤ R/4) (w : T x) :
    -C/R^2 * g.inner x w w ≤ K.planeTrace (cap ∘ raw ε S) x w := by
  let U := raw ε S
  have hu : ContMDiff Iᵣ IR ∞ U := raw_smooth h hε
  have hn : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (g.pos x w hw).le
  have hn' : -C/R^2 * g.inner x w w ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hC) (sq_nonneg _)) hn
  obtain ⟨ht,he⟩ := raw_trace h hε hx w
  change -C/R^2 * g.inner x w w ≤ K.planeTrace (cap ∘ U) x w
  by_cases h₀ : U x < Real.log (1/2)
  · have hg : cap ∘ U =ᶠ[𝓝 x] U := by
      filter_upwards [hu.continuous.continuousAt.eventually (gt_mem_nhds h₀)] with y hy
      exact cap_eq_self (show U y < _ from hy).le
    rw [K.planeTrace_local hg]
    exact hn'.trans ht
  by_cases h₁ : 0 < U x
  · have hg : cap ∘ U =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hu.continuous.continuousAt.eventually (lt_mem_nhds h₁)] with y hy
      exact cap_zero (show 0 < U y from hy).le
    rw [K.planeTrace_local hg,zero_trace]
    exact hn'
  have h₂ := le_of_not_gt h₀
  have hh := hm (U x) ⟨h₂,le_of_not_gt h₁⟩
  have hp : 1/2 ≤ ε/4 + S x := (Real.log_le_log_iff (by norm_num)
    (add_pos_of_pos_of_nonneg (by positivity) (h.nonneg x))).mp h₂
  let a := (mvfderiv Iᵣ U x w)^2
  let b := (mvfderiv Iᵣ U x (K.J x w))^2
  have hab : 0 ≤ a+b := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz : K.planeTrace U x w + (a+b) ≤ 2 * (A/R^2 * g.inner x w w) := by
    have h' := mul_le_mul_of_nonneg_right hp (add_nonneg ht hab)
    rw [← add_assoc,← he] at h'
    linarith only [h',h.upper x hx w]
  rw [trace_comp K hu cap_smooth]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hh.1 ht)
    (mul_le_mul_of_nonneg_right hh.2 hab))
  rw [← mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hM.le))
  have hm' := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (neg_le_neg hA) (sq_nonneg R)) hn
  exact hm'.trans_eq (by ring)

end ConePole

end CheegerColding.ConePotential
