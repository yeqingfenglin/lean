import PDEWeak.RoughContactScale
import PDEWeak.RoughContactLaws

/-!
# Rescaling to a ball of radius r

The two cases in Proposition 4.2 split at t = r/4. All constants
are explicit and uniform in the centre and the solution.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Filter Metric Set MeasureTheory InteriorCMA InteriorCMA.Density
open scoped Topology ComplexOrder ContDiff MatrixOrder ENNReal
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian complexHessian_add complexHessian_smul)
noncomputable section
namespace PDEWeak.RoughContact
variable {n : ℕ} {o x p : ComplexModel n} {u f g : ComplexModel n → ℝ}
  {a b c h t r m K κ θ M G D L I α δ A : ℝ}
local notation "X" => ComplexModel n

/-- The same density bounds work in all charts used in Proposition 4.2. -/
structure Prepared (o : X) (u g : X → ℝ) (α m G D K : ℝ) : Prop where
  grad : GradientBound u (ball o 2) α (K/(n:ℝ))
  laws : GreenLaws o u g
  estimate : RootBound o g m G 2 D
  floor : ∀ x ∈ closedBall o 1, m ≤ g x
  chart : ∀ p ∈ ball o 1, ∀ a : ℝ, 0 < a → a ≤ 1/2 →
    GreenLaws 0 (zoom p a u) (pull p a g) ∧
    RootBound 0 (pull p a g) m G 2 D ∧
    (∀ x ∈ closedBall (0 : X) 1, m ≤ pull p a g x)

/-- Enlarge the gradient bound by a factor of n for the trace estimate. -/
theorem prepare (hu : Continuous u) (hn : 2 ≤ n) (hα : 0 < α)
    (hm : 0 < m) (hL : 0 ≤ L) (hs : BTSolution (interiorBall o) u f)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hflo : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (hi : (∫ z in ball o 2, root f z) ≤ I) :
    Prepared o u (representative o (root f) L) α m (max 1 (rootUpper n (1/2) L I))
      (Rough.correction n L) (max 1 ((n:ℝ)*K)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨data,_⟩ := density_root_data hf hs.nonnegative hflo hL hl
  refine ⟨⟨grad.diff,?_⟩, laws_unit hu hn hα hm hL hs grad hf hflo hl hi,
    root_unit data hm hi, fun x hx => data.pointwise
      (closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hx), ?_⟩
  · have hn' : 0 < (n:ℝ) := by positivity
    have hle : K ≤ max 1 ((n:ℝ)*K)/(n:ℝ) :=
      (le_div_iff₀ hn').mpr (by rw [mul_comm]; exact le_max_right _ _)
    intro x hx y hy
    exact (grad.holder x hx y hy).trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · intro p hp a ha ha2
    exact ⟨laws_scaled hu hn hα hm hL hs grad hf hflo hl hi ha ha2 hp,
      root_scaled data hm hi ha ha2 hp⟩

def localCost (n : ℕ) (δ m G D K κ θ : ℝ) : ℝ :=
  (1/2:ℝ)^(-gamma n δ) * cost n δ m G D K κ θ + K*(1/4:ℝ)^(-δ)

theorem Bounds.localCost_pos (P : Bounds n α m G D K κ) (hθ : 0 < θ) :
    0 < localCost n (1-α) m G D K κ θ := by
  have hc := P.cost_pos hθ
  have hK := P.parameters.Kpos
  unfold localCost
  positivity

theorem Bounds.large (P : Bounds n α m G D K κ)
    (hq : error u (green u) t p ≤ K*t^(2-(1-α)))
    (hr : 0 < r) (hr' : r ≤ 1) (ht : r/4 ≤ t) :
    error u (green u) t p ≤ r^(-gamma n (1-α)) * (K*(1/4:ℝ)^(-(1-α))*t^2) := by
  have hK := P.parameters.Kpos
  have ht' : 0 < t := by linarith
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < r/4) ht
    (neg_nonpos.mpr P.parameters.nonneg)
  rw [show r/4 = r*(1/4) by ring, Real.mul_rpow hr.le (by norm_num)] at h
  have hc := Real.rpow_le_rpow_of_exponent_ge hr hr' (neg_le_neg P.delta_le_gamma)
  apply hq.trans
  rw [sub_eq_add_neg (2:ℝ), Real.rpow_add ht', Real.rpow_two, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    (by positivity : 0 ≤ K*t^2)).trans_eq
  ring

theorem Bounds.rescale (P : Bounds n α m G D K κ)
    (s : Prepared o u g α m G D K) (hθ : 0 < θ) (hθ' : θ < 1)
    (ht : 0 < t) (ht' : t ≤ 1/2) (hr : 0 < r) (hr' : r ≤ 1)
    (hp : p ∈ ball o 1) (hM : ∀ z ∈ closedBall p r, error u (green u) t z ≤ M) :
    error u (green u) t p ≤ θ*M +
      r^(-gamma n (1-α)) * (localCost n (1-α) m G D K κ θ * t^2) := by
  have hK := P.parameters.Kpos
  have hc := P.cost_pos hθ
  have hq := (P.scales s.laws s.grad s.estimate).point t ht ht' p (ball_subset_closedBall hp)
  have hM0 := hq.1.trans (hM p (mem_closedBall_self hr.le))
  unfold localCost
  rcases le_total (r/4) t with hlarge | hsmall
  · have h := P.large hq.2.1 hr hr' hlarge
    have hplus : 0 ≤ r^(-gamma n (1-α)) *
        ((1/2:ℝ)^(-gamma n (1-α))*cost n (1-α) m G D K κ θ * t^2) := by positivity
    linarith only [h,hplus,mul_nonneg hθ.le hM0]
  · have ha := half_pos hr
    have ha2 : r/2 ≤ 1/2 := by linarith
    obtain ⟨laws,root,hfloor⟩ := s.chart p hp _ ha ha2
    have hM' : ∀ z ∈ closedBall p (2*(r/2)), error u (green u) t z ≤ M := by
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hM
    have h := P.small s.grad ha ha2 hp laws root hfloor hθ hθ' ht (by linarith) hM'
    rw [show r/2 = r*(1/2) by ring, Real.mul_rpow hr.le (by norm_num)] at h
    have hplus : 0 ≤ r^(-gamma n (1-α)) * (K*(1/4:ℝ)^(-(1-α))*t^2) := by positivity
    linarith only [h,hplus]

end PDEWeak.RoughContact
