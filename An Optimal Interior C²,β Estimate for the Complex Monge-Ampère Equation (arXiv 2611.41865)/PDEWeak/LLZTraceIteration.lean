import PDEWeak.LLZTraceMaximum

/-!
# Finite iteration for the interior trace estimate

At each step the comparison error removes at least half the density
exponent from the initial loss. The number of steps is chosen before
the radius, the functions and their auxiliary constants.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Metric InteriorCMA
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)
open scoped ContDiff ComplexOrder
noncomputable section
namespace PDEWeak.Trace
variable {E : Type*} [MetricSpace E]
variable {n : ℕ} {m M D β σ r d : ℝ}

private theorem iterate (o : E) {A B K c e : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (he : 0 < e) (hd : 0 < d) (P j : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : E → ℝ,
      (∀ x ∈ ball o (1/4), F x ≤ K*r^(-(P:ℝ))) →
      (∀ p : E, closedBall p d ⊆ ball o (1/4) → ∀ U : ℝ, 0 < U →
        (∀ z ∈ closedBall p d, F z ≤ U) → F p ≤ A*r^(-c) + B*r^e*U) →
      ∀ x ∈ ball o (1/4-(j:ℝ)*d), F x ≤ L*r^(min (-c) ((j:ℝ)*e-P)) := by
  induction j with
  | zero =>
    refine ⟨K,hK,?_⟩
    intro r hr hr1 F h0 _ x hx
    simp only [Nat.cast_zero,zero_mul,sub_zero,zero_sub] at hx ⊢
    exact (h0 x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_right _ _)) hK.le)
  | succ j ih =>
    obtain ⟨L,hL,h⟩ := ih
    refine ⟨A+B*L,by positivity,?_⟩
    intro r hr hr1 F h0 hstep x hx
    have hsub : closedBall x d ⊆ ball o (1/4-(j:ℝ)*d) := by
      intro y hy
      rw [mem_ball,Nat.cast_succ] at hx
      exact mem_ball.mpr (by linarith [mem_closedBall.mp hy,dist_triangle y x o])
    have hsub' := hsub.trans (ball_subset_ball
      (show 1/4-(j:ℝ)*d ≤ 1/4 from sub_le_self _ (by positivity)))
    refine (hstep x hsub' _ (by positivity : 0 < L*r^(min (-c) ((j:ℝ)*e-P)))
      (fun z hz => h r hr hr1 F h0 hstep z (hsub hz))).trans ?_
    rw [add_mul, mul_mul_mul_comm B _ L _,← Real.rpow_add hr]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_left _ _)) hA.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1
    rw [Nat.cast_succ]
    rcases le_total (-c) ((j:ℝ)*e-P) with hmin|hmin
    · rw [min_eq_left hmin]
      exact (min_le_left _ _).trans (by linarith)
    rw [min_eq_right hmin]
    exact (min_le_right _ _).trans (by linarith)

/-- The initial power P disappears after finitely many fixed-width
restrictions. The coefficient B may depend on the width d. -/
theorem remove_power (o : E) {A K c e : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hc : 0 ≤ c) (he : 0 < e) (P : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ B : ℝ, 0 < B → ∃ L : ℝ, 0 < L ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : E → ℝ,
      (∀ x ∈ ball o (1/4), F x ≤ K*r^(-(P:ℝ))) →
      (∀ p : E, closedBall p d ⊆ ball o (1/4) → ∀ U : ℝ, 0 < U →
        (∀ z ∈ closedBall p d, F z ≤ U) → F p ≤ A*r^(-c) + B*r^e*U) →
      ∀ x ∈ closedBall o (1/8), F x ≤ L*r^(-c) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((P:ℝ)/e)
  rw [div_lt_iff₀ he] at hj
  let d := 1/(16*((j:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : (j:ℝ)*d < 1/8 := by
    unfold d
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨d,hd,?_⟩
  intro B hB
  obtain ⟨L,hL,h⟩ := iterate o hA hB hK he hd P j
  rw [min_eq_left (by linarith : -c ≤ (j:ℝ)*e-P)] at h
  refine ⟨L,hL,?_⟩
  intro r hr hr1 F h0 hstep x hx
  exact h r hr hr1 F h0 hstep _ (closedBall_subset_ball (by linarith) hx)

theorem neg_one_le (hr : 0 < r) (hr1 : r ≤ 1) {a : ℝ} (ha : a ≤ 0) : 1 ≤ r^a := by
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hr hr1 ha

def floorValue (n : ℕ) (m D σ r : ℝ) := m/(D*r^(-3*σ))^n

theorem comparison_floor (hD : 1 ≤ D) (hσ : 0 < σ) (hr : 0 < r) (hr1 : r ≤ 1)
    {W : Herm n} (hw : W.PosDef) (hm : 0 < m) (hd : m ≤ W.det.re)
    (ht : W.trace.re ≤ D*r^(-3*σ)) :
    (W - floorValue n m D σ r • (1:Herm n)).PosSemidef := by
  have h1 := one_le_mul_of_one_le_of_one_le hD
    (neg_one_le hr hr1 (by linarith : -3*σ ≤ 0))
  have h2 := one_pos.trans_le h1
  have h3 : floorValue n m D σ r ≤ m/(D*r^(-3*σ))^(n-1) :=
    div_le_div_of_nonneg_left hm.le (by positivity) (pow_le_pow_right₀ h1 (Nat.sub_le _ _))
  have hl := trace_floor hw.posSemidef hd h2 ht
  have aux := hl.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr h3))
  rw [sub_smul,sub_add_sub_cancel] at aux
  exact aux

def mainConstant (n : ℕ) (m M D : ℝ) := (n:ℝ)*M*(max 1 (2*(n:ℝ)*D^n/m))^n

theorem scale_main (hD : 1 ≤ D) (hσ : 0 < σ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hm : 0 < m) (hM : 0 < M) :
    (n:ℝ)*M*(max 1 (2*(n:ℝ)/floorValue n m D σ r))^n ≤
      mainConstant n m M D*r^(-(3*(n:ℝ)^2*σ)) := by
  have hD' := one_pos.trans_le hD
  let a := -3*σ*(n:ℝ)
  have ha : a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have he : 2*(n:ℝ)/floorValue n m D σ r = (2*(n:ℝ)*D^n/m)*r^a := by
    unfold floorValue a
    rw [mul_pow,Real.rpow_mul_natCast hr.le]
    field_simp
  have hb : max 1 (2*(n:ℝ)/floorValue n m D σ r) ≤
      max 1 (2*(n:ℝ)*D^n/m)*r^a := by
    rw [he]
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (neg_one_le hr hr1 ha))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ max (1:ℝ) _ from zero_le_one.trans (le_max_left _ _)) hb n)
      (by positivity : 0 ≤ (n:ℝ)*M)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,mainConstant,
    show a*(n:ℝ) = -(3*(n:ℝ)^2*σ) by unfold a; ring,mul_assoc ((n:ℝ)*M)]

theorem scale_error (hD : 1 ≤ D) (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d)
    (hm : 0 < m) (hsmall : 3*(n:ℝ)*σ ≤ β/2) :
    8*(D*r^β)/(floorValue n m D σ r*d^2) ≤
      (8*D*D^n/(m*d^2))*r^(β/2) := by
  have hD' := one_pos.trans_le hD
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr hr1
      (show β/2 ≤ β + (-3*σ)*(n:ℝ) by linarith))
    (by positivity : 0 ≤ 8*D*D^n/(m*d^2)))
  unfold floorValue
  rw [mul_pow,Real.rpow_add hr,Real.rpow_mul_natCast hr.le]
  exact le_of_eq (by field_simp)

end PDEWeak.Trace
