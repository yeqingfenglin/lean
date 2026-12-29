import CheegerColding.RadialImage
import CheegerColding.MeasuredLimit

/-!
# Transferring interpolation to expanding sampling domains

A distance error to all fixed-radius samples also controls distances
between any two points whose returns stay bounded. This gives inclusion
of entire radial images after taking small open neighborhoods.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.PointedLimit.BorelInverse

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  {p : ∀ i, X i} {L : PointedLimit o X p}
  (A : L.BorelInverse)

def liftSet (A : L.BorelInverse) (i : ℕ) (V : Set Y) : Set (X i) :=
  A.pull i ⁻¹' V ∩ closedBall (p i) (A.radius i)

theorem measurableSet_lift [∀ i, BorelSpace (X i)] (i : ℕ) {V : Set Y} (hV : MeasurableSet V) :
    MeasurableSet (A.liftSet i V) :=
  (hV.preimage (A.measurable i)).inter measurableSet_closedBall

private theorem error_bound {t ε a b c d e f : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (ha : |a-b| ≤ ε) (hc : |c-d| ≤ 2*ε) (he : |e-f| ≤ ε)
    (hd : d = (1-t)*b) (hf : f = t*b) :
    |c - (1-t)*a| + |e - t*a| ≤ 5*ε := by
  have hε := (abs_nonneg _).trans ha
  have h₁ : |(1-t)*(a-b)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht₁)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 ht.le)).trans ha
  have h₂ : |t*(a-b)| ≤ ε := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht₁).trans ha
  have h₃ : |c - (1-t)*a| ≤ 3*ε := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hc,abs_le.mp h₁,hd]
  have h₄ : |e - t*a| ≤ 2*ε := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp h₂,hf]
  linarith only [h₃,h₄]

theorem lift_radial [ProperSpace Y] (q : Y) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht₁ : t ≤ 1)
    {S U : Set Y} (hS : IsCompact S) (hs : S ⊆ ball q R) (hU : IsOpen U)
    (hu : radialImage q t S ⊆ U) :
    ∃ V : Set Y, IsOpen V ∧ S ⊆ V ∧ V ⊆ ball q R ∧ ∀ᶠ i in atTop,
      A.liftSet i V ⊆ ball (L.sample i q) (R+1) ∧
      radialImage (L.sample i q) t (A.liftSet i V) ⊆ A.liftSet i U := by
  obtain ⟨V,ε,hV,hsv,hvq,he,hstable⟩ := radialImage_stability hS hs hU hu
  let e := min (ε/5) 1
  have he' : 0 < e := lt_min (by positivity) zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have he₅ : 5*e ≤ ε := by linarith only [show e ≤ ε/5 from min_le_left _ _]
  let D := R + dist q o
  have hD : 0 < D := by unfold D; positivity
  have hq : q ∈ closedBall o D := mem_closedBall.mpr (le_add_of_nonneg_left hR.le)
  have htend : Tendsto (fun i => dist (L.sample i q) (p i)) atTop (𝓝 (dist q o)) := by
    simpa only [L.base] using L.dist_tendsto q o
  refine ⟨V,hV,hsv,hvq,?_⟩
  filter_upwards [A.tracks D hD e he',A.grows.eventually (eventually_ge_atTop (D+2)),
    htend.eventually (gt_mem_nhds (lt_add_one _))] with i hi hg hdist
  have hx (x : X i) (hx : x ∈ A.liftSet i V) : x ∈ ball (L.sample i q) (R+1) := by
    apply mem_ball.mpr
    linarith only [mem_ball.mp (hvq hx.1),he₁,(abs_le.mp (hi x hx.2 q hq)).1]
  refine ⟨fun x' hx' => hx x' hx',?_⟩
  rintro y ⟨x,hx',hxy,hyq⟩
  have hyq' : dist y (L.sample i q) ≤ R+1 :=
    hyq.trans_le ((mul_le_of_le_one_left dist_nonneg ht₁).trans (mem_ball.mp (hx x hx')).le)
  have hy : y ∈ closedBall (p i) (A.radius i) := by
    apply mem_closedBall.mpr
    unfold D at hg
    linarith only [hg,hdist,hyq',dist_triangle y (L.sample i q) (p i)]
  have hpy := hi y hy q hq
  have hpx := hi x hx'.2 q hq
  have hxb : A.pull i x ∈ closedBall o D :=
    mem_closedBall.mpr ((dist_triangle _ q _).trans (add_le_add (mem_ball.mp (hvq hx'.1)).le le_rfl))
  have hclose := hi x hx'.2 _ hxb
  rw [dist_self,zero_sub,abs_neg,abs_of_nonneg dist_nonneg] at hclose
  have hxy' : |dist (A.pull i x) (A.pull i y) - dist x y| ≤ 2*e := by
    have h₁ := hi y hy _ hxb
    have h₂ := abs_dist_sub_le x (L.sample i (A.pull i x)) y
    rw [dist_comm (A.pull i y),dist_comm y] at h₁
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,hclose]
  refine ⟨hstable _ hx'.1 _ (mem_closedBall.mpr ?_)
    ((error_bound ht ht₁ hpx hxy' hpy hxy hyq).trans he₅),hy⟩
  linarith only [(abs_le.mp hpy).2,hyq',he₁]

end CheegerColding.PointedLimit.BorelInverse
