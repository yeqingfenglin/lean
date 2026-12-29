import CheegerColding.FullRank
import CheegerColding.VertexLine

/-!
# Radial cones descend to Euclidean product factors

A geodesic ray that travels a positive distance in a single fiber
stays there beyond the marked point as well. This follows from
equality in the triangle inequality for the product metric.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {E Z : Type*} [MetricSpace E] [MetricSpace Z]
    {a b c : WithLp 2 (E × Z)}

theorem prod_second_le (a b : WithLp 2 (E × Z)) : dist a.snd b.snd ≤ dist a b := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [prod_dist_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem prod_vertical_iff : a.fst = b.fst ↔ dist a.snd b.snd = dist a b := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
  constructor
  · intro h; simp [h]
  · intro h
    exact dist_eq_zero.mp (by nlinarith only [h])

theorem prod_vertical_between (hac : a.fst = c.fst)
    (h : dist a b + dist b c = dist a c) : a.fst = b.fst := by
  apply prod_vertical_iff.mpr
  have h₀ := prod_vertical_iff.mp hac
  exact (prod_second_le _ _).antisymm (by
    linarith only [h₀,h,prod_second_le b c,dist_triangle a.snd b.snd c.snd])

theorem prod_vertical_beyond (hab : a.fst = b.fst) (hp : 0 < dist a b)
    (h : dist a b + dist b c = dist a c) : a.fst = c.fst := by
  have h₀ := prod_vertical_iff.mp hab
  have hd := pow_le_pow_left₀ dist_nonneg (dist_triangle a.snd b.snd c.snd) 2
  have h₁ := prod_dist_sq a c
  rw [hab,← h] at h₁
  rw [h₀] at hd
  have hle : dist b c ≤ dist b.snd c.snd := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hd,h₁,prod_dist_sq b c]
  exact hab.trans (prod_vertical_iff.mpr ((prod_second_le _ _).antisymm hle))

theorem RadialCone.factor (h : RadialCone a) : RadialCone a.snd := by
  let f (z : Z) : WithLp 2 (E × Z) := WithLp.toLp 2 (a.fst,z)
  have hi : Isometry f := Isometry.of_dist_eq (factor_dist a.fst)
  have he : f a.snd = a := rfl
  have hd (z : Z) : dist a (f z) = dist a.snd z := hi.dist_eq _ _
  constructor
  · intro x b y s hs hs' hb hx
    have ht := h.cosine (f x) (f b) (f y) s hs hs' (by rw [hd,hd,hb])
      (by rw [hi.dist_eq,hd,hx])
    rwa [hi.dist_eq,hd,hd,hi.dist_eq] at ht
  · intro x hx
    obtain ⟨γ,h₀,hx',hγ⟩ := h.rays (f x) (fun hh => hx (hi.injective (hh.trans he.symm)))
    have hp := dist_pos.mpr hx.symm
    rw [hd] at hx'
    have hm (t : ℝ) (ht : 0 ≤ t) : dist a (γ t) = t := by
      have hh := hγ 0 t le_rfl ht
      rwa [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht] at hh
    have hv (t : ℝ) (ht : 0 ≤ t) : a.fst = (γ t).fst := by
      rcases le_total t (dist a.snd x) with hle|hle
      · apply prod_vertical_between (a := a) (b := γ t) (c := f x) rfl
        rw [hm _ ht,hd,← hx',hγ _ _ ht hp.le,Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · apply prod_vertical_beyond (a := a) (b := f x) (c := γ t) rfl (by rw [hd]; exact hp)
        rw [hm _ ht,hd,← hx',hγ _ _ hp.le ht,Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
    refine ⟨fun t => (γ t).snd,congrArg WithLp.snd h₀,congrArg WithLp.snd hx',?_⟩
    intro s t hs ht
    exact (prod_vertical_iff.mp ((hv s hs).symm.trans (hv t ht))).trans (hγ s t hs ht)

end CheegerColding