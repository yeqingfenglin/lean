import PDEWeak.StepData

/-!
# A single Gibbs step with an arbitrarily small gradient coefficient

Use the local Poisson estimate of KE-ball at a radius inversely proportional
to the input gradient, capped by half the distance to the boundary. In the
interior the oscillation is small by proximity to a fixed continuous function.
Near the sphere the linear barrier replaces the oscillation estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
open Metric Set
open scoped ContDiff Laplacian
open KEBall

namespace PDEWeak

variable {n : ℕ}

/-- Choose the additive constant and the uniform neighborhood before
choosing the two potentials or a bound on the input gradient. -/
theorem gibbs_step_gradient (hn : 0 < n) {γ B δ : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    {w : E n → ℝ} (hw : ContinuousOn w (closedUnitBall n)) (hδ : 0 < δ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ q v : E n → ℝ, GibbsStep γ B q v →
      (∀ x ∈ closedUnitBall n, |v x - w x| ≤ η) →
      ∀ G : ℝ, 0 ≤ G → (∀ x ∈ closedUnitBall n, ‖fderiv ℝ q x‖ ≤ G) →
        ∀ x ∈ closedUnitBall n, ‖fderiv ℝ v x‖ ≤ C + δ*G := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b,T,hb,hT,hpoisson⟩ := gibbs_step_poisson hn hγ B
  obtain ⟨P,hP,hlocal⟩ := exists_local_poisson_gradient_constant (V := E n)
  let ρ := δ / (2*P*T)
  let ε := ρ*δ / (2*P)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨τ,hτ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E n) 1).uniformContinuousOn_of_continuous hw)
      (ε / 3) (by positivity)
  let N := 1 + B + ρ / τ
  have hN : 0 < N := by unfold N; positivity
  refine ⟨3*P*b + δ*N,ε / 3,by positivity,by positivity,?_⟩
  intro q v h hclose G hG hgrad
  obtain ⟨hbar,hlap⟩ := hpoisson q v h
  let R := ρ / (N+G)
  have hNG := add_pos_of_pos_of_nonneg hN hG
  have hR : 0 < R := div_pos hρ hNG
  have hRτ : R < τ := by
    apply (div_lt_iff₀ hNG).mpr
    rw [mul_comm]
    apply (div_lt_iff₀ hτ).mp
    unfold N
    linarith
  let L := T * (1 + G^2)
  have hL : 0 ≤ L := by unfold L; positivity
  have hbound : P * R * L ≤ δ / 2 * (N + G) := by
    have hN1 : 1 + G ≤ N + G := by
      unfold N
      linarith [div_pos hρ hτ]
    have hs : 1 + G^2 ≤ (N+G)^2 :=
      (show 1 + G^2 ≤ (1+G)^2 by linarith).trans (pow_le_pow_left₀ (by positivity) hN1 2)
    calc
      _ ≤ P * R * (T * (N+G)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hT.le) (by positivity)
      _ = δ / 2 * (N+G) := by
        unfold R ρ
        field_simp
  have hcl : closure (unitBall n) = closedUnitBall n := closure_ball _ one_ne_zero
  intro x hx
  apply le_on_closure (s := unitBall n) (f := fun z => ‖fderiv ℝ v z‖)
    (g := fun _ => 3*P*b + δ*N + δ*G) _
    (h.hv.fderiv_right (m := ∞) (by simp)).continuous.norm.continuousOn
    continuousOn_const (by rw [hcl]; exact hx)
  intro y hy
  have hy1 := mem_ball_zero_iff.mp hy
  let r := min ((1-‖y‖)/2) R
  have hr : 0 < r := lt_min (half_pos (sub_pos.mpr hy1)) hR
  have hrR : r ≤ R := min_le_right _ _
  have hsub : closedBall y r ⊆ unitBall n := by
    intro z hz
    have hdist := dist_triangle z y (0 : E n)
    simp only [dist_zero_right] at hdist
    exact mem_ball_zero_iff.mpr (by linarith only [hdist,mem_closedBall.mp hz,hy1,
      (show r ≤ (1-‖y‖)/2 from min_le_left _ _)])
  have hsrc : P * r * L ≤ δ / 2 * (N + G) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR hP.le) hL).trans hbound
  rcases le_total ((1-‖y‖)/2) R with hr₁ | hr₂
  · have hre : r = (1-‖y‖)/2 := min_eq_left hr₁
    have hlocalbar (z : E n) (hz : z ∈ closedBall y r) : ‖v z‖ ≤ 3*b*r := by
      have hdist := dist_triangle y z (0 : E n)
      simp only [dist_zero_right,dist_comm y z] at hdist
      have hnear : 1 - ‖z‖ ≤ 3*r := by linarith only [hdist,mem_closedBall.mp hz,hre]
      exact (hbar z (ball_subset_closedBall (hsub hz))).trans
        ((mul_le_mul_of_nonneg_left hnear hb.le).trans_eq (by ring))
    have hp := hlocal v h.hv y r (3*b*r) L hr (by positivity) hL hlocalbar
      (fun z hz => hlap G hG hgrad z (hsub hz))
    rw [mul_div_cancel_right₀ _ hr.ne'] at hp
    linarith only [hp,hsrc,mul_pos hδ hNG]
  · have hre : r = R := min_eq_right hr₂
    let f (z : E n) := v z - v y
    have hf : ContDiff ℝ ∞ f := h.hv.sub contDiff_const
    have hdf : fderiv ℝ f = fderiv ℝ v := funext fun _ => fderiv_sub_const (v y)
    have hl (z : E n) (hz : z ∈ closedBall y r) : ‖Δ f z‖ ≤ L := by
      have he : Δ f z = Δ v z := by
        simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
          iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdf]
      rw [he]
      exact hlap G hG hgrad z (hsub hz)
    have hamp (z : E n) (hz : z ∈ closedBall y r) : ‖f z‖ ≤ ε := by
      have hz' := ball_subset_closedBall (hsub hz)
      have hy' := ball_subset_closedBall hy
      have hmid := hmod z hz' y hy' (((mem_closedBall.mp hz).trans hrR).trans_lt hRτ)
      rw [Real.dist_eq] at hmid
      change ‖v z - v y‖ ≤ ε
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨hz₁,hz₂⟩ := abs_le.mp (hclose z hz')
      obtain ⟨hy₁,hy₂⟩ := abs_le.mp (hclose y hy')
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hmid
      constructor <;> linarith only [hz₁,hz₂,hy₁,hy₂,h₁,h₂]
    have hp := hlocal f hf y r ε L hr hε.le hL hamp hl
    have he : P * (ε / r) = δ / 2 * (N + G) := by
      rw [hre]
      unfold ε R
      field_simp
    rw [hdf, mul_add, he] at hp
    linarith only [hp,hsrc,mul_pos hP hb]

end PDEWeak
