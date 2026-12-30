import CheegerColding.ProductCone
import CheegerColding.LimitLine
import CheegerColding.BlowDownBasic

/-!
# Lines in rescaled residual factors

A long minimizing segment projects to a minimizing segment in the
residual factor. A lower bound for its transverse slope gives two
distant poles there. If the segment passes within a vanishing relative
distance of the center, the limit contains a line through that center.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Metric Set Filter
open scoped Topology

namespace CheegerColding.BlowDown

private theorem projection_lengths {a b c d A B x y : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : A^2 = a^2 + b^2) (hq : B^2 = c^2 + d^2)
    (hc' : (A+B)^2 = x^2 + y^2) (hx' : x ≤ a + c) (hy' : y ≤ b + d) :
    b + d = y ∧ A*d = b*B := by
  have h₁ := pow_le_pow_left₀ hx hx' 2
  have h₂ := pow_le_pow_left₀ hy hy' 2
  have h₃ : A*B ≤ a*c + b*d := by linarith only [hp,hq,hc',h₁,h₂]
  have h₄ : (a*c+b*d)^2 + (a*d-b*c)^2 = (A*B)^2 := by
    rw [mul_pow,hp,hq]
    ring
  have h₅ : A*B = a*c + b*d := h₃.antisymm <| le_of_sq_le_sq
    (by linarith only [h₄,sq_nonneg (a*d-b*c)]) (mul_nonneg hA hB)
  have h₆ : (A*c-a*B)^2 + (A*d-b*B)^2 = 0 := by
    calc
      _ = A^2 * (c^2 + d^2) + (a^2 + b^2) * B^2 - 2*(A*B)*(a*c+b*d) := by ring
      _ = 0 := by rw [← hp,← hq,← h₅]; ring
  refine ⟨?_,sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [h₆,sq_nonneg (A*c-a*B),sq_nonneg (A*d-b*B)]))⟩
  rw [← sq_eq_sq₀ (add_nonneg hb hd) hy]
  linarith only [h₁,h₂,hp,hq,hc',h₅]

/-- Equality in the product triangle inequality gives constant speed
of each projection, including when one projection is constant. -/
theorem residual_between {E Y : Type*} [MetricSpace E] [MetricSpace Y]
    {p y z : WithLp 2 (E × Y)} (h : dist p y + dist y z = dist p z) :
    dist p.snd y.snd + dist y.snd z.snd = dist p.snd z.snd ∧
    dist p y * dist y.snd z.snd = dist p.snd y.snd * dist y z :=
  projection_lengths dist_nonneg dist_nonneg
    dist_nonneg dist_nonneg dist_nonneg dist_nonneg (prod_dist_sq p y)
    (prod_dist_sq y z) (by rw [h,prod_dist_sq]) (dist_triangle _ _ _) (dist_triangle _ _ _)

variable {k : ℕ} {Y Z : Type} [MetricSpace Y] [MetricSpace Z]

/-- A radial extension near a marked point in the product supplies
a distant pole in its residual factor. -/
theorem residual_pole {a R r t : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hr₂ : r ≤ a/2) (ht : 1 ≤ t)
    {p x y z : Model k Y} (hp : a ≤ dist p.snd x.snd) (hx : dist p x ≤ R)
    (hne : dist x y ≤ r/t) (he : dist p y + dist y z = dist p z)
    (hfar : t*r ≤ dist y z) :
    (a/2)/(R+1) * t - 1 ≤ dist z.snd x.snd / r ∧
    excess p.snd z.snd x.snd / r ≤ 2 * (1/t) := by
  have hn := (prod_second_le x y).trans hne
  have he' := residual_between he
  have hn' : dist x y ≤ r := hne.trans (div_le_self hr.le ht)
  have hn₂ := (prod_second_le x y).trans hn'
  have hy : a/2 ≤ dist p.snd y.snd := by
    linarith only [dist_triangle p.snd y.snd x.snd,hp,hn₂,hr₂,dist_comm x.snd y.snd]
  have hpy : dist p y ≤ R+1 := by linarith only [hx,dist_triangle p x y,hn',hr₁]
  have hzy : (a/2)/(R+1)*t*r ≤ dist y.snd z.snd := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < R+1),
      mul_assoc,mul_comm _ (R+1)]
    calc
      _ ≤ dist p.snd y.snd * dist y z := mul_le_mul hy hfar (by positivity) dist_nonneg
      _ = _ := he'.2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpy dist_nonneg
  constructor
  · rw [le_div_iff₀ hr,sub_mul,one_mul]
    linarith only [hzy,hn₂,dist_triangle y.snd x.snd z.snd,
      dist_comm x.snd y.snd,dist_comm z.snd x.snd]
  · rw [div_le_iff₀ hr]
    exact (excess_le_of_between he'.1).trans ((mul_le_mul_of_nonneg_left hn (by norm_num)).trans_eq
      (by ring))

/-- The projecting poles come from longer and longer segments passing
closer and closer to the centers in the rescaled product. -/
theorem line_in_residual [ProperSpace Z] (hs : HasSegments Y)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {p : Model k Y} {q : ℕ → Model k Y} {r : ℕ → Ioi (0 : ℝ)}
    (hr : ∀ i, (r i).val ≤ 1 ∧ (r i).val ≤ a/2 ∧ (r i).val ≤ a/((i:ℝ)+1))
    (hp : ∀ i, a ≤ dist p.snd (q i).snd) (hx : ∀ i, dist p (q i) ≤ R)
    (he : ∀ i, ∃ y z : Model k Y, dist (q i) y ≤ (r i).val / ((i:ℝ)+1) ∧
      dist p y + dist y z = dist p z ∧ ((i:ℝ)+1)*(r i).val ≤ dist y z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : Z}
    (L : PointedLimit v (fun i => Rescaling Y (r (φ i))) (fun i => ⟨(q (φ i)).snd⟩)) :
    ∃ γ : ℝ → Z, Isometry γ ∧ γ 0 = v := by
  choose y z hy he hz using he
  have H (i : ℕ) := residual_pole hR (r i).property (hr i).1 (hr i).2.1
    (show 1 ≤ (i:ℝ)+1 by simp) (hp i) (hx i) (hy i) (he i) (hz i)
  have ht : Tendsto (fun i => (φ i : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (φ i:ℝ)).le)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  refine L.line_of_distant_poles (a := fun _ => ⟨p.snd⟩) (b := fun i => ⟨(z (φ i)).snd⟩)
    (fun _ => Rescaling.hasSegments hs _) ?_ ?_ ?_
  · apply tendsto_atTop_mono _ ht
    intro i
    rw [Rescaling.dist_eq,le_div_iff₀ (r (φ i)).property,mul_comm]
    exact ((le_div_iff₀ (by positivity : 0 < (φ i:ℝ)+1)).mp (hr (φ i)).2.2).trans (hp (φ i))
  · have hc : 0 < (a/2)/(R+1) := by positivity
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [(ht.const_mul_atTop hc).eventually (eventually_ge_atTop (b+1))] with i hi
    exact (le_sub_iff_add_le.mpr hi).trans (H (φ i)).1
  · have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul (2:ℝ)
    rw [mul_zero] at hlim
    refine squeeze_zero (fun i => excess_nonneg _ _ _) (fun i => ?_) hlim
    simp only [excess,Rescaling.dist_eq,← add_div,← sub_div]
    exact (H (φ i)).2

end CheegerColding.BlowDown
