import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blowing up a regular point of a limit at infinity

We use pointed ball approximations in the direction from the limit to the
approximating spaces. At each fixed tolerance we keep the center within a
controlled multiple of the final scale. The diagonal sequence needs no
uniform bound on this multiple. No curvature or measure hypotheses enter
this metric argument.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter
open scoped Topology

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]

/-- A pointed approximation to radius `R`, with target distances divided by
`r`. The radius estimate for a preimage avoids any assumption on the map
outside the ball under consideration. -/
structure BallApprox (y : Y) (f : Y → X) (r R ε : ℝ) : Prop where
  distortion : ∀ a b, dist a y ≤ R → dist b y ≤ R →
    |dist (f a) (f b) / r - dist a b| ≤ ε
  dense : ∀ x, dist x (f y) / r ≤ R →
    ∃ a, dist a y ≤ dist x (f y) / r + ε ∧ dist x (f a) / r ≤ ε

/-- Arbitrarily good approximations to a pointed limit along unbounded scales. -/
def AtInfinity (p : X) (o : Z) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ L : ℝ,
    ∃ (r : ℝ) (f : Z → X), 0 < r ∧ L < r ∧ f o = p ∧ BallApprox o f r R ε

/-- Arbitrarily good approximations to a pointed tangent along scales
converging to zero. No uniqueness of the tangent is assumed. -/
def TangentAt (q : Z) (y : Y) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ l : ℝ, 0 < l →
    ∃ (s : ℝ) (g : Y → Z), 0 < s ∧ s < l ∧ g y = q ∧ BallApprox y g s R ε

variable {p : X} {o q : Z} {y : Y}

theorem BallApprox.mono {f : Y → X} {r R R' ε ε' : ℝ} (h : BallApprox y f r R ε)
    (hR : R' ≤ R) (hε : ε ≤ ε') : BallApprox y f r R' ε' := by
  refine ⟨fun a b ha hb => (h.distortion a b (ha.trans hR) (hb.trans hR)).trans hε, ?_⟩
  intro x hx
  obtain ⟨a,ha,he⟩ := h.dense x (hx.trans hR)
  exact ⟨a,ha.trans (by gcongr),he.trans hε⟩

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

/-- At fixed radius and tolerance the chosen tangent scale remains fixed.
Thus arbitrarily large final scales are possible with a common bound on
the normalized distance of the center from the original point. -/
theorem fixed_tolerance (hInf : AtInfinity p o) (ht : TangentAt q y)
    (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, ∃ (r : ℝ) (f : Y → X),
      0 < r ∧ L < r ∧ dist p (f y) ≤ C * r ∧ BallApprox y f r R ε := by
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨s,g,hs,_,_,hg⟩ := ht (R+3*δ) (by positivity) δ hδ 1 zero_lt_one
  refine ⟨(dist (g y) o + δ*s)/s,by positivity,fun L => ?_⟩
  obtain ⟨r,f,hr,hL,hp,hf⟩ := hInf (dist (g y) o + (R+4*δ)*s) (by positivity)
    (δ*s) (by positivity) (L/s)
  refine ⟨r*s,f ∘ g,mul_pos hr hs,(div_lt_iff₀ hs).mp hL,?_,
    (BallApprox.comp hr hs hR hδ hf hg).mono le_rfl (by unfold δ; linarith)⟩
  have hu := (abs_le.mp (hf.distortion (g y) o
    (le_add_of_nonneg_right (by positivity)) (by simp; positivity))).2
  rw [← hp,Function.comp_apply,dist_comm,mul_comm r s,← mul_assoc,div_mul_cancel₀ _ hs.ne']
  exact (div_le_iff₀ hr).mp (by linarith only [hu])

/-- The moving basepoints are the images of the model basepoint. -/
structure BlowDown (X : Type*) [MetricSpace X] {Y : Type*} [MetricSpace Y] (y : Y) where
  sample : ℕ → Y → X
  scale : ℕ → ℝ
  pos : ∀ i, 0 < scale i
  grows : Tendsto scale atTop atTop
  approx : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    BallApprox y (sample i) (scale i) R ε

/-- It suffices to control one expanding ball and a single error threshold
for each index of the sequence. -/
def BlowDown.ofApproximations (r : ℕ → ℝ) (f : ℕ → Y → X)
    (hr : ∀ i, 0 < r i) (hi : ∀ i : ℕ, (i : ℝ) < r i)
    (hf : ∀ i : ℕ, BallApprox y (f i) (r i) ((i : ℝ)+1) (1 / ((i : ℝ)+1))) :
    BlowDown X y := by
  refine ⟨f,r,hr,tendsto_atTop_mono (fun i => (hi i).le) tendsto_natCast_atTop_atTop,?_⟩
  intro R _ ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with i hR he
  exact (hf i).mono (hR.trans (le_add_of_nonneg_right zero_le_one)) he.le

/-- A tangent at a point of a pointed limit at infinity is a moving-center
limit at infinity of the original space. -/
theorem diagonal (hInf : AtInfinity p o) (ht : TangentAt q y) :
    Nonempty (BlowDown X y) := by
  have h (i : ℕ) : ∃ (r : ℝ) (f : Y → X), 0 < r ∧ (i : ℝ) < r ∧
      BallApprox y f r (i+1) (1 / ((i : ℝ)+1)) := by
    obtain ⟨_,_,hc⟩ := fixed_tolerance hInf ht (i+1) (by positivity)
      (1 / ((i : ℝ)+1)) (by positivity)
    obtain ⟨r,f,hr,hi,_,hf⟩ := hc i
    exact ⟨r,f,hr,hi,hf⟩
  choose r f hr hi hf using h
  exact ⟨BlowDown.ofApproximations r f hr hi hf⟩

namespace BlowDown

variable (D : BlowDown X y)

def center (i : ℕ) : X := D.sample i y

/-- Pointwise distance convergence with the original, unscaled target metric. -/
theorem dist_tendsto (a b : Y) :
    Tendsto (fun i => dist (D.sample i a) (D.sample i b) / D.scale i) atTop
      (𝓝 (dist a b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [D.approx (dist a y + dist b y + 1) (by positivity) (ε/2) (by positivity)]
    with i hi
  rw [Real.dist_eq]
  exact (hi.distortion a b (by linarith [dist_nonneg (x := b) (y := y)])
    (by linarith [dist_nonneg (x := a) (y := y)])).trans_lt (by linarith)

/-- One family of reverse maps works simultaneously for every error tolerance.
Choose approximate minimizers over the model ball of radius two. Neither
continuity nor metric properness of the comparison maps is required. -/
theorem projections :
    ∃ g : ℕ → X → Y, (∀ i x, dist (D.center i) x ≤ D.scale i → dist (g i x) y ≤ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, dist (D.center i) x ≤ D.scale i →
        dist (D.sample i (g i x)) x < D.scale i * ε := by
  have hex (i : ℕ) (x : X) : ∃ a : Y, dist a y ≤ 2 ∧ ∀ b : Y, dist b y ≤ 2 →
      dist x (D.sample i a) / D.scale i <
        dist x (D.sample i b) / D.scale i + 1 / ((i : ℝ)+1) := by
    let S := {t : ℝ | ∃ b : Y, dist b y ≤ 2 ∧ dist x (D.sample i b) / D.scale i = t}
    have hn : S.Nonempty := ⟨_,y,by simp,rfl⟩
    have hb : BddBelow S := by
      refine ⟨0,?_⟩
      rintro _ ⟨b,_,rfl⟩
      exact div_nonneg dist_nonneg (D.pos i).le
    obtain ⟨t,⟨a,ha,rfl⟩,ht⟩ := exists_lt_of_csInf_lt hn
      (show sInf S < sInf S + 1 / ((i : ℝ)+1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨a,ha,fun b hb' => ht.trans_le (add_le_add_left (csInf_le hb ⟨b,hb',rfl⟩) _)⟩
  choose g hg he using hex
  refine ⟨g,fun i x _ => hg i x,fun ε hε => ?_⟩
  let δ := min 1 (ε/2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  filter_upwards [D.approx 1 zero_lt_one δ hδ,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))]
    with i hi hi'
  intro x hx
  have hx' : dist x (D.sample i y) / D.scale i ≤ 1 := by
    rw [div_le_iff₀ (D.pos i),one_mul,dist_comm]
    exact hx
  obtain ⟨b,hb,he'⟩ := hi.dense x hx'
  have hb' : dist b y ≤ 2 := by linarith only [hb,hx',show δ ≤ 1 from min_le_left ..]
  rw [dist_comm,mul_comm,← div_lt_iff₀ (D.pos i)]
  change 1 / ((i : ℝ)+1) < ε/2 at hi'
  linarith only [he i x b hb',he',hi',show δ ≤ ε/2 from min_le_right ..]

end BlowDown
end KahlerRigidity.CheegerColding
