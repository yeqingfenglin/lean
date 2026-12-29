import CheegerColding.BlowDownRegular

/-!
# Euclidean moving limits at infinity

The approximation estimates in the first two lemmas follow the proofs in
`KahlerRigidity.CheegerColding.Diagonal` and `MovingLimit`. Regular points
then yield Euclidean approximations at arbitrarily large scales.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]
    {p : X} {o q : Z} {y : Y}

/-- Compose two approximations at different scales, allowing the second
basepoint to lie away from the first. A tolerance of `δ * s` on the outer
map contributes only `δ` after zooming in. -/
theorem BallApprox.comp {f : Z → X} {g : Y → Z} {r s R δ : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hR : 0 < R) (hδ : 0 < δ)
    (hf : BallApprox o f r (dist (g y) o + (R + 4*δ)*s) (δ*s))
    (hg : BallApprox y g s (R+3*δ) δ) :
    BallApprox y (f ∘ g) (r*s) R (3*δ) := by
  let S := dist (g y) o + (R + 4*δ)*s
  have hds := mul_pos hδ hs
  have hRs := mul_pos hR hs
  have hq : dist (g y) o ≤ S := by unfold S; linarith
  have hmap (a : Y) (ha : dist a y ≤ R+3*δ) : dist (g a) o ≤ S := by
    have hu := (abs_le.mp (hg.distortion a y ha (by simp; positivity))).2
    have hv : dist (g a) (g y) ≤ (R+4*δ)*s := (div_le_iff₀ hs).mp (by linarith)
    unfold S
    linarith only [hv,dist_triangle (g a) (g y) o]
  have hscaled (z w : Z) (hz : dist z o ≤ S) (hw : dist w o ≤ S) :
      |dist (f z) (f w) / (r*s) - dist z w / s| ≤ δ := by
    rw [div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact hf.distortion z w hz hw
  constructor
  · intro a b ha hb
    have ha' : dist a y ≤ R+3*δ := by linarith
    have hb' : dist b y ≤ R+3*δ := by linarith
    have hu := abs_le.mp (hscaled (g a) (g b) (hmap a ha') (hmap b hb'))
    have hv := abs_le.mp (hg.distortion a b ha' hb')
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith
  · intro x hx
    simp only [Function.comp_apply] at hx ⊢
    have hx' : dist x (f (g y)) / r ≤ R*s := by
      rw [div_mul_eq_div_div] at hx
      exact (div_le_iff₀ hs).mp hx
    have hxo : dist x (f o) / r ≤ dist (g y) o + (R+δ)*s := by
      have ht := div_le_div_of_nonneg_right (dist_triangle x (f (g y)) (f o)) hr.le
      rw [add_div] at ht
      have hu := (abs_le.mp (hf.distortion (g y) o hq (by simp; positivity))).2
      linarith only [ht,hx',hu]
    obtain ⟨z,hz,hxz⟩ := hf.dense x (by linarith only [hxo,hds])
    have hz' : dist z o ≤ S := by unfold S; linarith only [hz,hxo,hds]
    have hxz' : dist x (f z) / (r*s) ≤ δ := by
      rw [div_mul_eq_div_div, div_le_iff₀ hs]
      exact hxz
    have hzq : dist z (g y) / s ≤ dist x (f (g y)) / (r*s) + 2*δ := by
      have ht := div_le_div_of_nonneg_right (dist_triangle (f z) x (f (g y))) (mul_pos hr hs).le
      rw [add_div,dist_comm (f z) x] at ht
      linarith only [ht,hxz',(abs_le.mp (hscaled z (g y) hz' hq)).1]
    obtain ⟨a,ha,hza⟩ := hg.dense z (by linarith only [hzq,hx,hδ])
    refine ⟨a,by linarith only [ha,hzq],?_⟩
    have hga := hmap a (by linarith only [ha,hzq,hx])
    have ht := div_le_div_of_nonneg_right (dist_triangle x (f z) (f (g a))) (mul_pos hr hs).le
    rw [add_div] at ht
    linarith only [ht,hxz',hza,(abs_le.mp (hscaled z (g a) hz' hga)).2]

theorem MovingLimit.tangent (h : MovingLimit p o) (ht : TangentAt q y) :
    MovingLimit p y := by
  intro R hR ε hε
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,g,hs,_,_,hg⟩ := ht (R+3*δ) (by positivity) δ hd 1 zero_lt_one
  obtain ⟨C,hC,hlarge⟩ := h (dist (g y) o + (R+4*δ)*s) (by positivity)
    (δ*s) (by positivity)
  refine ⟨(C + (dist (g y) o + δ*s))/s,by positivity,fun L => ?_⟩
  obtain ⟨r,f,hr,hL,hp,hf⟩ := hlarge (L/s)
  refine ⟨r*s, f ∘ g, mul_pos hr hs, (div_lt_iff₀ hs).mp hL, ?_,
    (BallApprox.comp hr hs hR hd hf hg).mono le_rfl (by unfold δ; linarith)⟩
  have hu := (abs_le.mp (hf.distortion (g y) o
    (le_add_of_nonneg_right (by positivity)) (by simp; positivity))).2
  rw [Function.comp_apply, mul_comm r s,← mul_assoc,div_mul_cancel₀ _ hs.ne',add_mul]
  refine (dist_triangle p (f o) _).trans (add_le_add hp ?_)
  rw [dist_comm]
  exact (div_le_iff₀ hr).mp (by linarith only [hu])

variable {m : ℕ}

/-- Every proper moving limit has a Euclidean tangent that can itself
be realized as a moving limit of the original metric. -/
theorem MovingLimit.euclidean_tangent [ProperSpace Z] (h : MovingLimit p o)
    (M : RicciModel m 0 X) (hm : 0 < m) {U : Set Z} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∃ j ≤ m+1, TangentAt q (0 : Flat j) ∧ MovingLimit p (0 : Flat j) := by
  obtain ⟨q,hq,j,hj,ht,_⟩ := h.regular_in_open M hm hU hne
  exact ⟨q,hq,j,hj,ht,h.tangent ht⟩

/-- No separate existence or regularity assumption on the limit at
infinity is required. -/
theorem exists_euclidean_movingLimit (M : RicciModel m 0 X) (hm : 0 < m) (p : X) :
    ∃ j ≤ m+1, MovingLimit p (0 : Flat j) := by
  obtain ⟨Z,d,hZ,o,h⟩ := exists_atInfinity M p
  let _ : MetricSpace Z := d
  obtain ⟨_,_,j,hj,_,h⟩ := h.moving.euclidean_tangent M hm isOpen_univ ⟨o,mem_univ _⟩
  exact ⟨j,hj,h⟩

end CheegerColding.BlowDown
