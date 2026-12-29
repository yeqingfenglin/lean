import CheegerColding.MetricCone
import CheegerColding.ConeAngle
import CheegerColding.ConeLaw

/-!
# Linear interpolation at every radius

The distance formula on the unit segment also controls points beyond
the unit sphere by applying it with the reciprocal parameter. Two
applications recover the full Euclidean cone distance.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

variable {Y : Type*} [MetricSpace Y] {o : Y}

/-- Intrinsic data needed to recognize a complete radial cone. -/
structure RadialCone (o : Y) : Prop where
  cosine : RadialCosineLaw o
  rays : ∀ x : Y, x ≠ o → ∃ γ : ℝ → Y, γ 0 = o ∧ γ (dist o x) = x ∧
    ∀ s t, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = dist s t

/-- A point at radius r on the ray corresponding to a unit point u. -/
structure OnRadius (o u : Y) (r : ℝ) (x : Y) : Prop where
  unit : dist o u = 1
  length : dist o x = r
  along : dist u x = |1-r|

variable {u v x y : Y} {r s : ℝ}

theorem RadialCone.exists_onRadius (h : RadialCone o) (hu : dist o u = 1)
    (hr : 0 ≤ r) : ∃ x, OnRadius o u r x := by
  have hne : u ≠ o := fun hh => by rw [hh,dist_self] at hu; norm_num at hu
  obtain ⟨γ,h₀,h₁,hγ⟩ := h.rays u hne
  rw [hu] at h₁
  refine ⟨γ r,hu,?_,?_⟩
  · have hh := hγ 0 r le_rfl hr
    rwa [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hr] at hh
  · have hh := hγ 1 r zero_le_one hr
    rwa [h₁,Real.dist_eq] at hh

theorem RadialCone.exists_direction (h : RadialCone o) (hx : x ≠ o) :
    ∃ u, OnRadius o u (dist o x) x := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := h.rays x hx
  refine ⟨γ 1,?_,rfl,?_⟩
  · have hh := hγ 0 1 le_rfl zero_le_one
    simpa only [h₀,Real.dist_eq,zero_sub,abs_neg,abs_one] using hh
  · have hh := hγ 1 (dist o x) zero_le_one dist_nonneg
    rwa [h₁,Real.dist_eq] at hh

theorem OnRadius.dist_sq (h : OnRadius o u r x) (hc : RadialCosineLaw o) (q : Y) :
    dist q x ^ 2 = (1-r)*dist o q ^ 2 + r*dist q u ^ 2 - r*(1-r) := by
  have hr := dist_nonneg.trans_eq h.length
  rcases le_total r 1 with h'|h'
  · have he : dist x u = (1-r)*dist o u := by
      rw [dist_comm,h.along,abs_of_nonneg (sub_nonneg.mpr h'),h.unit,mul_one]
    have hi := hc u x q r hr h' (by rw [h.length,h.unit,mul_one]) he
    simpa only [coneChord,h.unit,one_pow,mul_one] using hi
  · have hp := zero_lt_one.trans_le h'
    have h₁ : dist o u = (1/r)*dist o x := by rw [h.unit,h.length]; field_simp
    have h₂ : dist u x = (1-1/r)*dist o x := by
      rw [h.along,abs_of_nonpos (sub_nonpos.mpr h'),h.length]
      field_simp
      ring
    have hi := hc x u q (1/r) (by positivity) (one_div_le_one_div_of_le
      zero_lt_one h' |>.trans (by simp)) h₁ h₂
    rw [coneChord,h.length] at hi
    field_simp at hi
    linarith only [hi]

def unitAngle (u v : Y) := Real.arccos (1 - dist u v ^ 2/2)

theorem cos_unitAngle (hu : dist o u = 1) (hv : dist o v = 1) :
    cos (unitAngle u v) = 1 - dist u v ^ 2/2 := by
  have hd : dist u v ≤ 2 := by linarith only [dist_triangle u o v,dist_comm u o,hu,hv]
  exact cos_arccos (by linarith only [pow_le_pow_left₀ dist_nonneg hd 2])
    (by linarith only [sq_nonneg (dist u v)])

theorem OnRadius.dist_eq (hx : OnRadius o u r x) (hy : OnRadius o v s y)
    (hc : RadialCosineLaw o) : dist x y = coneDistance r s (unitAngle u v) := by
  apply (sq_eq_sq₀ dist_nonneg (coneDistance_nonneg _ _ _)).mp
  rw [coneDistance_sq,cos_unitAngle hx.unit hy.unit,hy.dist_sq hc,
    dist_comm x v,hx.dist_sq hc v,hx.length,hy.unit,dist_comm v u]
  ring

theorem OnRadius.unique (hx : OnRadius o u r x) (hy : OnRadius o u r y)
    (hc : RadialCosineLaw o) : x = y := by
  apply dist_eq_zero.mp
  rw [hx.dist_eq hy hc]
  simp [unitAngle]

theorem unit_onRadius (hu : dist o u = 1) : OnRadius o u 1 u :=
  ⟨hu,hu,by simp⟩

end CheegerColding