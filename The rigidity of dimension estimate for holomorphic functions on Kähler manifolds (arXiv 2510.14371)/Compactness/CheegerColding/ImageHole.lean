import CheegerColding.ControlSet

/-!
# Pulling balls in the complement of a distance chart back to the ambient space
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {K A : Set Y} {f : Y → Z}
  {x y a : Y} {D r R : ℝ}

private theorem image_radius_le (hk : K ⊆ controlSet D r f) (hx : x ∈ K)
    (hR : R < r) (hD : 0 < D) (ha : a ∈ ball x R) :
    infDist (f a) (f '' K) ≤ D * R := by
  have ht : dist x a < R := by rwa [dist_comm,← mem_ball]
  apply (infDist_le_dist_of_mem (mem_image_of_mem f hx)).trans
  rw [dist_comm]
  exact (hk hx a (ht.trans hR)).1.trans (mul_le_mul_of_nonneg_left ht.le hD.le)

theorem image_hole (hK : IsCompact K) (hf : Continuous f)
    (hbi : BiLipOn D K f) (hk : K ⊆ controlSet D r f) (hx : x ∈ K)
    (hD : 0 < D) (hR : R < r) (hr : 2*D*D*R + R < r)
    (ha : a ∈ ball x R \ K) :
    let d := infDist (f a) (f '' K)
    0 < d ∧ d ≤ D * R ∧ ball (f a) d ⊆ closedBall (f x) (2*D*R) \ (f '' K) ∧
      ∃ b ∈ K, ∀ y ∈ ball x R, f y ∈ ball (f a) (4*d) → y ∈ ball b (5*D*d) := by
  let d := infDist (f a) (f '' K)
  have hfx := mem_image_of_mem f hx
  have hn : (f '' K).Nonempty := ⟨f x,hfx⟩
  have hc := hK.image hf
  obtain ⟨_,⟨b,hb,rfl⟩,he⟩ := hc.exists_infDist_eq_dist hn (f a)
  have hd : d = dist (f a) (f b) := he
  have ha' : dist x a < R := by rw [dist_comm]; exact mem_ball.mp ha.1
  have hu := image_radius_le hk hx hR hD ha.1
  have hx' : dist (f x) (f a) ≤ D * R :=
    (hk hx a (ha'.trans hR)).1.trans (mul_le_mul_of_nonneg_left ha'.le hD.le)
  have hb' : dist b x ≤ 2 * D * D * R := by
    rw [dist_comm]
    apply (hbi x hx b hb).2.trans
    have ht : dist (f x) (f b) ≤ D * R + D * R :=
      (dist_triangle _ (f a) _).trans (add_le_add hx' (he.ge.trans hu))
    exact (mul_le_mul_of_nonneg_left ht hD.le).trans_eq (by ring)
  have hnear (y : Y) (hy : y ∈ ball x R) : dist b y < r := by
    linarith only [hr,hb',mem_ball.mp hy,dist_triangle_right b y x]
  have hp : 0 < d := by
    by_contra! h
    have hzero : dist (f b) (f a) = 0 := by
      rw [dist_comm,← hd]
      exact h.antisymm infDist_nonneg
    have hh := (hk hb a (hnear a ha.1)).2
    rw [hzero,mul_zero] at hh
    exact ha.2 ((dist_le_zero.mp hh) ▸ hb)
  refine ⟨hp,hu,?_,b,hb,?_⟩
  · intro t ht
    have htd : dist t (f a) < d := mem_ball.mp ht
    constructor
    · rw [mem_closedBall]
      change d ≤ D * R at hu
      linarith only [htd,hu,hx',dist_triangle_right t (f x) (f a)]
    intro hh
    exact htd.not_ge ((infDist_le_dist_of_mem hh).trans_eq (dist_comm _ _))
  · intro y hy hy'
    have hh : dist (f y) (f a) < 4*d := mem_ball.mp hy'
    have ht : dist (f b) (f y) < 5*d := by
      linarith only [dist_triangle_right (f b) (f y) (f a),hh,hd,dist_comm (f b) (f a)]
    rw [mem_ball,dist_comm]
    exact (hk hb y (hnear y hy)).2.trans_lt
      ((mul_lt_mul_of_pos_left ht hD).trans_eq (by ring))

end CheegerColding