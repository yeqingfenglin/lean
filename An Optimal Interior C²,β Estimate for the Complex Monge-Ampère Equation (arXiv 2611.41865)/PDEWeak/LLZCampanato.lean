import PDEWeak.LLZCampanatoDyadic

/-!
# A uniform Campanato criterion for second derivatives

Summing the two coefficient estimates produces a single Taylor polynomial
at each centre. Its remainder has the requested power at every radius.
No continuity, differentiability or compatibility between approximating
polynomials is required as an input.
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
open Metric Filter
open scoped Topology
noncomputable section
namespace PDEWeak.Campanato

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E} {u : E → ℝ} {β C R : ℝ}

private theorem transfer {A B : E →L[ℝ] ℝ} {P Q : Hess E} {r M N : ℝ}
    (hr : 0 < r) (hd : dist y x ≤ r)
    (he : |u y-poly (u x) A P (y-x)| ≤ 2*(C*r^(2+β)))
    (hA : ‖A-B‖ ≤ M*r^(1+β)) (hP : ‖P-Q‖ ≤ N*r^β) :
    |u y-poly (u x) B Q (y-x)| ≤ (2*C+M+N/2)*r^(2+β) := by
  rw [dist_eq_norm] at hd
  have h1 := ((A-B).le_opNorm (y-x)).trans
    ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hA hr.le))
  have h2 := (eval_norm_bound (P-Q) (y-x)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (norm_nonneg (P-Q))).trans
      (mul_le_mul_of_nonneg_right hP (sq_nonneg _)))
  rw [Real.norm_eq_abs,sub_apply,Real.rpow_add hr,Real.rpow_one,abs_le] at h1
  rw [sub_apply,sub_apply,abs_le] at h2
  rw [poly,Real.rpow_add hr,Real.rpow_two,abs_le] at he ⊢
  constructor <;> linarith

def taylorFactor (C β : ℝ) :=
  (2*C + tailFactor (8*C) (1+β) + tailFactor (64*C) β / 2) * 2^(2+β)

theorem taylorFactor_pos (hβ : 0 < β) (hC : 0 < C) : 0 < taylorFactor C β := by
  have ha := tailFactor_pos (show 0 < 8*C by positivity) (show 0 < 1+β by positivity)
  have hb := tailFactor_pos (show 0 < 64*C by positivity) hβ
  unfold taylorFactor
  positivity

/-- It suffices to have a sequence of independent approximants at the
dyadic scales based at R. -/
theorem taylor_of_dyadic (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R)
    (h : ∀ j, Approx u x (scale R j) (C * scale R j ^ (2+β))) :
    ∃ A P, Taylor u x A P β (taylorFactor C β) R := by
  choose L H hsym he using fun j => (h j).center (scale_pos hR j)
  have hdiff (j : ℕ) := coefficient_step hβ hC (scale_pos hR j) (hsym j)
    (hsym (j+1)) (he j) (by simpa only [scale_succ] using he (j+1))
  obtain ⟨A,_,hA⟩ := scale_limit (f := L) (D := 8*C) (by positivity : 0 < 1+β)
    hR (fun j => by rw [norm_sub_rev]; exact (hdiff j).1)
  obtain ⟨P,hlim,hP⟩ := scale_limit (f := H) (D := 64*C) hβ
    hR (fun j => by rw [norm_sub_rev (H j) (H (j+1))]; exact (hdiff j).2)
  refine ⟨A,P,?_,?_⟩
  · intro v w
    have hl (a b : E) : Tendsto (fun j => H j a b) atTop (𝓝 (P a b)) :=
      ((show Continuous (fun T : Hess E => T a b) by fun_prop).tendsto P).comp hlim
    exact tendsto_nhds_unique ((hl v w).congr (fun j => hsym j v w)) (hl w v)
  intro y hy
  rcases eq_or_ne y x with rfl | hne
  · simp [poly,Real.zero_rpow (show 2+β ≠ 0 by positivity)]
  obtain ⟨j,hj,hj'⟩ := scale_cover (dist_pos.mpr hne) (mem_closedBall.mp hy)
  have ht := transfer (scale_pos hR j) hj (he j y (mem_closedBall.mpr hj)) (hA j) (hP j)
  have ha := tailFactor_pos (show 0 < 8*C by positivity) (show 0 < 1+β by positivity)
  have hb := tailFactor_pos (show 0 < 64*C by positivity) hβ
  refine ht.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (scale_pos hR j).le hj' (show 0 ≤ 2+β by positivity))
    (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) dist_nonneg,taylorFactor,mul_assoc]

/-- The dyadic form of the criterion. -/
theorem of_dyadic (o : E) (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : E → ℝ,
      (∀ x ∈ ball o 1, ∀ j, Approx u x (scale R j) (C * scale R j ^ (2+β))) →
      ContDiffOn ℝ 2 u (ball o 1) ∧ ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ D * dist y x ^ β := by
  obtain ⟨D,hD,hd⟩ := of_taylor o hβ (taylorFactor_pos hβ hC) hR
  exact ⟨D,hD,fun u hu => hd u fun x hx => taylor_of_dyadic hβ hC hR (hu x hx)⟩

/-- Uniform approximation by polynomials of degree at most two yields
twice continuous differentiability and a uniform Hessian seminorm. -/
theorem of_approx (o : E) (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : E → ℝ,
      (∀ x ∈ ball o 1, ∀ r, 0 < r → r ≤ R → Approx u x r (C*r^(2+β))) →
      ContDiffOn ℝ 2 u (ball o 1) ∧ ∀ x ∈ ball o 1, ∀ y ∈ ball o 1,
        ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) x‖ ≤ D * dist y x ^ β := by
  obtain ⟨D,hD,hd⟩ := of_dyadic o hβ hC hR
  exact ⟨D,hD,fun u hu => hd u fun x hx j => hu x hx _ (scale_pos hR j) (scale_le hR j)⟩

end PDEWeak.Campanato
