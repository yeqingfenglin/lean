import CheegerColding.ConeLink
import CheegerColding.FlatRigidity

/-!
# Antipodes and normal directions in a splitting cone

Opposite directions extend to a complete line through the vertex.
A nontrivial zero level of its Busemann function supplies a common
angular midpoint.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

variable {Y : Type*} [MetricSpace Y] {o : Y} {h : RadialCone o}
  {u v : ConeLink h}

theorem SplitsLines.nontrivial_zero_level (hl : SplitsLines Y)
    (hd : 1 < dimH (univ : Set Y)) {γ : ℝ → Y} (hγ : Isometry γ) :
    ∃ x, x ≠ γ 0 ∧ busemann γ x = 0 := by
  by_contra! hn
  obtain ⟨e,he⟩ := hl γ hγ
  have h₀ (z : ZeroLevel (busemann γ)) : z.val = γ 0 := by
    by_contra hz
    exact hn z.val hz z.property
  have hs : Function.Surjective γ := by
    intro x
    let a := busemann γ x
    have hz : (e (γ a)).snd = (e x).snd :=
      Subtype.ext ((h₀ _).trans (h₀ _).symm)
    refine ⟨a,dist_eq_zero.mp ?_⟩
    have hi := prod_dist_sq (e (γ a)) (e x)
    rw [e.dist_eq,he,he,busemann_line hγ,hz,dist_self] at hi
    rw [dist_self] at hi
    nlinarith only [hi]
  let f : ℝ ≃ᵢ Y := ⟨Equiv.ofBijective γ ⟨hγ.injective,hs⟩,hγ⟩
  have hh := f.dimH_univ
  rw [Real.dimH_univ_eq_finrank,Module.finrank_self,Nat.cast_one] at hh
  exact hd.ne hh

namespace ConeLink

def ray (u : ConeLink h) (t : ℝ) := h.isometry (MetricCone.atRadius t u)

@[simp] theorem ray_zero (u : ConeLink h) : u.ray 0 = o := by simp [ray]

theorem ray_onRadius (u : ConeLink h) {r : ℝ} (hr : 0 ≤ r) :
    OnRadius o u.val r (u.ray r) := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [ray_zero]
    exact ⟨u.unit,dist_self _,by rw [dist_comm,u.unit]; simp⟩
  rw [ray,MetricCone.atRadius_pos hr]
  exact onRadius_point u hr

@[simp] theorem ray_one (u : ConeLink h) : u.ray 1 = u.val :=
  (u.ray_onRadius zero_le_one).unique (unit_onRadius u.unit) h.cosine

theorem ray_dist (u : ConeLink h) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (u.ray s) (u.ray t) = dist s t := by
  rw [ray,ray,h.isometry.dist_eq,MetricCone.dist_atRadius hs ht,dist_self,
    min_eq_right pi_pos.le,coneDistance_zero,Real.dist_eq]

theorem opposite_dist (huv : dist u v = π) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (u.ray s) (v.ray t) = s+t := by
  rw [ray,ray,h.isometry.dist_eq,MetricCone.dist_atRadius hs ht,huv,min_self]
  apply (sq_eq_sq₀ (coneDistance_nonneg _ _ _) (add_nonneg hs ht)).mp
  rw [coneDistance_sq,cos_pi]
  ring

theorem antipodal_line (huv : dist u v = π) :
    ∃ γ : ℝ → Y, Isometry γ ∧ γ 0 = o ∧ γ 1 = u.val ∧ γ (-1) = v.val := by
  let γ (t : ℝ) := if 0 ≤ t then u.ray t else v.ray (-t)
  refine ⟨γ,Isometry.of_dist_eq ?_,by simp [γ],by simp [γ],by simp [γ]⟩
  intro s t
  unfold γ
  split_ifs with hs ht ht
  · exact u.ray_dist hs ht
  · rw [opposite_dist huv hs (by linarith),Real.dist_eq,abs_of_nonneg (by linarith),sub_eq_add_neg]
  · rw [dist_comm,opposite_dist huv ht (by linarith),Real.dist_eq,
      abs_of_nonpos (by linarith)]
    ring
  · rw [v.ray_dist (by linarith) (by linarith),Real.dist_eq,Real.dist_eq,
      neg_sub_neg,abs_sub_comm]

theorem right_angle_of_perpendicular {x : Y} (hx : x ≠ o) (u w : ConeLink h)
    (hw : OnRadius o w.val (dist o x) x)
    (he : dist x u.val ^ 2 = dist x o ^ 2 + 1) : dist u w = π/2 := by
  have hr := dist_pos.mpr (Ne.symm hx)
  have ht := hw.dist_sq h.cosine u.val
  rw [dist_comm u.val x,he,dist_comm x o,u.unit] at ht
  have hv : dist u.val w.val ^ 2 = 2 := by
    apply mul_left_cancel₀ hr.ne'
    linarith only [ht]
  apply strictAntiOn_cos.injOn ⟨dist_nonneg,dist_le_pi _ _⟩
    ⟨(half_pos pi_pos).le,half_le_self pi_pos.le⟩
  rw [cos_dist,hv,cos_pi_div_two]
  norm_num

theorem antipodal_midpoint (hl : SplitsLines Y) (hd : 1 < dimH (univ : Set Y))
    (huv : dist u v = π) : ∃ w : ConeLink h, dist u w = π/2 ∧ dist v w = π/2 := by
  obtain ⟨γ,hγ,h₀,h₁,h₂⟩ := antipodal_line huv
  obtain ⟨x,hx,hx'⟩ := hl.nontrivial_zero_level hd hγ
  rw [h₀] at hx
  obtain ⟨z,hz⟩ := h.exists_direction hx
  let w : ConeLink h := ⟨z,hz.unit⟩
  refine ⟨w,right_angle_of_perpendicular hx u w hz ?_,
    right_angle_of_perpendicular hx v w hz ?_⟩
  · simpa only [h₁,h₀,hx',mul_zero,sub_zero,one_pow] using hl.line_formula hγ x 1
  · simpa [h₂,h₀,hx'] using hl.line_formula hγ x (-1)

end ConeLink

end CheegerColding