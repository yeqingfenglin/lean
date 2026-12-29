import CheegerColding.ConeDistance

/-!
# Recovering the angular triangle inequality from radial distances

For two successive angles of sum less than π the straight chord
meets the intermediate ray inside the unit ball. Its intersection
radius is computed using only the addition formulas for sine and
cosine.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

variable {a b c t : ℝ}

private theorem chord_portion (ha : 0 ≤ sin a) (hb : 0 ≤ sin b)
    (ht : (sin a + sin b)*t = sin (a+b)) :
    (sin a + sin b)*coneDistance 1 t a = sin a*coneDistance 1 1 (a+b) := by
  apply (sq_eq_sq₀ (mul_nonneg (add_nonneg ha hb) (coneDistance_nonneg _ _ _))
    (mul_nonneg ha (coneDistance_nonneg _ _ _))).mp
  rw [mul_pow,mul_pow,coneDistance_sq,coneDistance_sq]
  calc
    _ = ((sin a+sin b)*cos a-(sin a+sin b)*t)^2 + ((sin a+sin b)*sin a)^2 := by
      linarith only [congrArg (fun u => (sin a+sin b)^2*u) (sin_sq_add_cos_sq a)]
    _ = sin a ^ 2 * ((cos a-cos b)^2 + (sin a+sin b)^2) := by
      rw [ht,sin_add]
      ring
    _ = _ := by
      rw [cos_add]
      congr 1
      linarith only [sin_sq_add_cos_sq a,sin_sq_add_cos_sq b]

theorem exists_chord_intersection (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b < π) :
    ∃ t ∈ Icc (0:ℝ) 1,
      coneDistance 1 t a + coneDistance t 1 b = coneDistance 1 1 (a+b) := by
  rcases ha.eq_or_lt with rfl|ha
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩
  have ha' := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hb' := sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have hp : 0 < sin a+sin b := by positivity
  let t := sin (a+b)/(sin a+sin b)
  have ht : (sin a+sin b)*t = sin (a+b) := mul_div_cancel₀ _ hp.ne'
  have ht' : 0 ≤ t := div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) hab.le) hp.le
  have ht'' : t ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    rw [ht,sin_add,mul_one]
    linarith only [mul_le_of_le_one_right ha'.le (cos_le_one b),
      mul_le_of_le_one_left hb' (cos_le_one a)]
  refine ⟨t,⟨ht',ht''⟩,?_⟩
  have h₁ := chord_portion ha'.le hb' ht
  have h₂ := chord_portion hb' ha'.le (t := t) (by rw [add_comm (sin b),add_comm b]; exact ht)
  rw [add_comm (sin b),add_comm b,coneDistance_comm 1 t b] at h₂
  apply mul_left_cancel₀ hp.ne'
  rw [mul_add,h₁,h₂,add_mul]

theorem angle_triangle_of_radial (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ π)
    (h : ∀ t ∈ Icc (0:ℝ) 1,
      coneDistance 1 1 c ≤ coneDistance 1 t a + coneDistance t 1 b) :
    c ≤ a+b := by
  by_contra! hlt
  obtain ⟨t,ht,he⟩ := exists_chord_intersection ha hb (hlt.trans_le hc)
  exact (coneDistance_strict zero_lt_one zero_lt_one (add_nonneg ha hb) hc hlt).not_ge
    ((h t ht).trans_eq he)

end CheegerColding