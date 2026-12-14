import CheegerColding.Product
import Mathlib.Tactic.Positivity

/-!
# Quantitative product comparison on closed balls

An approximate translation controls height and squared distance to
every test point in a fixed ball. A thin closed slab around height zero
provides the factor with its original distance. To handle the boundary
we shorten the real coordinate when projecting to the product ball,
and shorten the shift when matching a point in the reverse direction.
No choice of a continuous translation or a nearest point is needed.
-/

noncomputable section
set_option autoImplicit false
namespace CheegerColding

open Metric Set Filter
open scoped Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Approximate the squared-distance translation rule at a prescribed
scale. The destination of the shift need not lie in the original ball. -/
def HasApproxTranslations (b : X → ℝ) (p : X) (R ε : ℝ) : Prop :=
  ∀ x ∈ closedBall p R, ∀ t : ℝ, |t| ≤ R → ∃ u : X,
    |b u - (b x + t)| ≤ ε ∧ ∀ y ∈ closedBall p (2*R),
      |dist u y ^ 2 - (dist x y ^ 2 + 2*t*(b x - b y) + t^2)| ≤ ε

/-- A correspondence of closed balls with both centers paired. -/
structure BallCorrespondence (p : X) (q : Y) (R δ : ℝ) (C : X → Y → Prop) : Prop where
  center : C p q
  left : ∀ x ∈ closedBall p R, ∃ y ∈ closedBall q R, C x y
  right : ∀ y ∈ closedBall q R, ∃ x ∈ closedBall p R, C x y
  distortion : ∀ {x x' y y'}, C x y → C x' y' → |dist x x' - dist y y'| ≤ δ

/-- The two terms accommodate the distance and squared-distance errors. -/
def slabWidth (ε : ℝ) := Real.sqrt ε + ε

/-- A compact approximation to the zero level in a proper source. -/
abbrev ZeroSlab (b : X → ℝ) (p : X) (R ε : ℝ) :=
  {z : X // z ∈ closedBall p R ∧ |b z| ≤ slabWidth ε}

/-- The distortion bound in the closed-ball correspondence. -/
def productError (R ε : ℝ) :=
  6 * slabWidth ε + Real.sqrt (2 * ((1 + 5*R) * ε) + 4 * slabWidth ε ^ 2)

theorem productError_tendsto (R : ℝ) :
    Tendsto (productError R) (𝓝 0) (𝓝 0) := by
  have h : Continuous (productError R) := by unfold productError slabWidth; fun_prop
  simpa [productError,slabWidth] using h.tendsto 0

variable {b : X → ℝ} {p : X} {R ε : ℝ}

theorem compact_zeroSlab [ProperSpace X] (hb : LipschitzWith 1 b) (p : X) (R ε : ℝ) :
    CompactSpace (ZeroSlab b p R ε) := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_closedBall p R).inter_right (isClosed_le hb.continuous.abs continuous_const)

private theorem width_nonneg (hε : 0 ≤ ε) : 0 ≤ slabWidth ε :=
  add_nonneg (Real.sqrt_nonneg _) hε

private theorem width_sq (hε : 0 ≤ ε) : ε ≤ slabWidth ε ^ 2 := by
  exact (Real.sq_sqrt hε).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (le_add_of_nonneg_right hε) _)

/-- The basepoint of the comparison product. -/
def slabOrigin (hp : b p = 0) (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    WithLp 2 (ℝ × ZeroSlab b p R ε) :=
  WithLp.toLp 2 (0,⟨p,mem_closedBall_self hR,by rw [hp,abs_zero]; exact width_nonneg hε⟩)

/-- The residual after removing the difference in heights. No positivity
of this expression is needed to compare two matched pairs. -/
private def residual (b : X → ℝ) (x y : X) := dist x y ^ 2 - (b x - b y)^2

private theorem residual_comm (b : X → ℝ) (x y : X) : residual b x y = residual b y x := by
  unfold residual
  rw [dist_comm]
  ring

private theorem height_bound (hb : LipschitzWith 1 b) (hp : b p = 0) {x : X}
    (hx : x ∈ closedBall p R) : |b x| ≤ R := by
  have h := hb.dist_le_mul x p
  rw [hp,Real.dist_eq,sub_zero] at h
  simpa using h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (by simp))

private theorem translated_residual (hb : LipschitzWith 1 b) (hp : b p = 0)
    (hR : 0 ≤ R) {x u : X} {t : ℝ} (hx : x ∈ closedBall p R)
    (hu : u ∈ closedBall p R) (ht : |t| ≤ R) (hheight : |b u - (b x + t)| ≤ ε)
    (hd : ∀ y ∈ closedBall p (2*R),
      |dist u y ^ 2 - (dist x y ^ 2 + 2*t*(b x - b y) + t^2)| ≤ ε)
    (y : X) (hy : y ∈ closedBall p R) :
    |residual b u y - residual b x y| ≤ (1 + 5*R) * ε := by
  have h₁ := hd y (closedBall_subset_closedBall (by linarith : R ≤ 2*R) hy)
  have h₂ : |b u + b x + t - 2*b y| ≤ 5*R := by
    have h₃ := abs_le.mp (height_bound hb hp hx)
    have h₄ := abs_le.mp (height_bound hb hp hu)
    have h₅ := abs_le.mp (height_bound hb hp hy)
    have h₆ := abs_le.mp ht
    rw [abs_le]
    constructor <;> linarith
  have he : residual b u y - residual b x y =
      (dist u y ^ 2 - (dist x y ^ 2 + 2*t*(b x - b y) + t^2)) -
      (b u + b x + t - 2*b y) * (b u - (b x + t)) := by unfold residual; ring
  rw [he,add_mul,one_mul]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  rw [abs_mul]
  exact mul_le_mul h₂ hheight (abs_nonneg _) (by positivity)

private theorem shorten (a : ℝ) (ha : 0 ≤ a) {t : ℝ} (ht : a < |t|) :
    ∃ s : ℝ, |s| + a = |t| ∧ |t - s| = a := by
  rcases le_total 0 t with ht'|ht'
  · rw [abs_of_nonneg ht'] at ht
    refine ⟨t-a,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr ht),abs_of_nonneg ht',sub_add_cancel]
    · rw [sub_sub_cancel,abs_of_nonneg ha]
  · rw [abs_of_nonpos ht'] at ht
    refine ⟨t+a,?_,?_⟩
    · rw [abs_of_neg (by linarith : t+a < 0),abs_of_nonpos ht']
      ring
    · rw [show t - (t+a) = -a by ring,abs_neg,abs_of_nonneg ha]

private theorem shorten_sq (hε : 0 ≤ ε) {t s : ℝ}
    (he : |s| + slabWidth ε = |t|) :
    s^2 + 2 * |s| * slabWidth ε + ε ≤ t^2 := by
  have hh := congrArg (fun r : ℝ => r^2) he
  simp only [add_sq,sq_abs] at hh
  linarith only [hh,width_sq hε]

private theorem radial_iff (hp : b p = 0) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (u : WithLp 2 (ℝ × ZeroSlab b p R ε)) :
    u ∈ closedBall (slabOrigin hp hR hε) R ↔
      u.fst^2 + dist u.snd.val p ^ 2 ≤ R^2 := by
  rw [mem_closedBall,← sq_le_sq₀ dist_nonneg hR,prod_dist_sq]
  change dist u.fst (0 : ℝ) ^ 2 + dist u.snd.val p ^ 2 ≤ R^2 ↔ _
  rw [Real.dist_eq,sub_zero,sq_abs]

private def SlabMatch (b : X → ℝ) (p : X) (R ε : ℝ)
    (x : X) (u : WithLp 2 (ℝ × ZeroSlab b p R ε)) : Prop :=
  x ∈ closedBall p R ∧ |b x - u.fst| ≤ 3*slabWidth ε ∧
    ∀ y ∈ closedBall p R, |residual b x y - residual b u.snd.val y| ≤ (1 + 5*R)*ε


private theorem match_self (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (z : ZeroSlab b p R ε) (t : ℝ) (ht : |t| ≤ slabWidth ε) :
    SlabMatch b p R ε z.val (WithLp.toLp 2 (t,z)) := by
  refine ⟨z.property.1,?_,?_⟩
  · change |b z.val - t| ≤ _
    exact (abs_sub _ _).trans (by linarith only [z.property.2,ht,width_nonneg hε])
  · intro y _
    change |residual b z.val y - residual b z.val y| ≤ _
    rw [sub_self,abs_zero]
    positivity

private theorem match_left (hb : LipschitzWith 1 b) (hp : b p = 0)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (ht : HasApproxTranslations b p R ε)
    (x : X) (hx : x ∈ closedBall p R) :
    ∃ u ∈ closedBall (slabOrigin hp hR hε) R, SlabMatch b p R ε x u := by
  rcases le_or_gt |b x| (slabWidth ε) with hu|hu
  · let z : ZeroSlab b p R ε := ⟨x,hx,hu⟩
    refine ⟨WithLp.toLp 2 (0,z),(radial_iff hp hR hε _).mpr ?_,
      match_self hR hε z 0 (by rw [abs_zero]; exact width_nonneg hε)⟩
    change (0 : ℝ)^2 + dist x p ^ 2 ≤ R^2
    rw [zero_pow (by decide : 2 ≠ 0),zero_add]
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hx) _
  obtain ⟨s,hs,hs'⟩ := shorten _ (width_nonneg hε) hu
  have hbx : |-b x| ≤ R := by rw [abs_neg]; exact height_bound hb hp hx
  obtain ⟨z,hz,hz'⟩ := ht x hx _ hbx
  have hzε : |b z| ≤ ε := by simpa using hz
  have hzR : s^2 + dist z p ^ 2 ≤ R^2 := by
    have h := (abs_le.mp (hz' p (mem_closedBall_self (by positivity)))).2
    rw [hp] at h
    have hw := mul_nonneg (abs_nonneg s) (width_nonneg hε)
    nlinarith only [h,hw,shorten_sq hε hs,pow_le_pow_left₀ dist_nonneg
      (mem_closedBall.mp hx) 2]
  have hmem : z ∈ closedBall p R := mem_closedBall.mpr
    ((sq_le_sq₀ dist_nonneg hR).mp (by linarith [sq_nonneg s]))
  let v : ZeroSlab b p R ε := ⟨z,hmem,hzε.trans (le_add_of_nonneg_left (Real.sqrt_nonneg ε))⟩
  refine ⟨WithLp.toLp 2 (s,v),(radial_iff hp hR hε _).mpr hzR,hx,?_,?_⟩
  · change |b x - s| ≤ _
    linarith only [hs',width_nonneg hε]
  · intro y hy
    rw [abs_sub_comm]
    exact translated_residual hb hp hR hx hmem hbx hz hz' y hy

private theorem match_right (hb : LipschitzWith 1 b) (hp : b p = 0)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (ht : HasApproxTranslations b p R ε)
    (u : WithLp 2 (ℝ × ZeroSlab b p R ε)) (hu : u ∈ closedBall (slabOrigin hp hR hε) R) :
    ∃ x ∈ closedBall p R, SlabMatch b p R ε x u := by
  rcases le_or_gt |u.fst| (slabWidth ε) with ha|ha
  · exact ⟨u.snd.val,u.snd.property.1,match_self hR hε u.snd u.fst ha⟩
  have hr := (radial_iff hp hR hε u).mp hu
  have hut : |u.fst| ≤ R := (sq_le_sq₀ (abs_nonneg _) hR).mp (by
    rw [sq_abs]
    linarith only [hr,sq_nonneg (dist u.snd.val p)])
  obtain ⟨t,ht',he⟩ := shorten _ (width_nonneg hε) ha
  have htr : |t| ≤ R := by linarith only [ht',hut,width_nonneg hε]
  obtain ⟨x,hx,hx'⟩ := ht u.snd.val u.snd.property.1 t htr
  have hmem : x ∈ closedBall p R := by
    have h := (abs_le.mp (hx' p (mem_closedBall_self (by positivity)))).2
    rw [hp] at h
    have hm : t * b u.snd.val ≤ |t| * slabWidth ε := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left u.snd.property.2 (abs_nonneg _)
    apply mem_closedBall.mpr
    apply (sq_le_sq₀ dist_nonneg hR).mp
    linarith only [h,hm,hr,shorten_sq hε ht']
  refine ⟨x,hmem,hmem,?_,translated_residual hb hp hR u.snd.property.1 hmem htr hx hx'⟩
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp u.snd.property.2
  have h₃ := abs_le.mp he.le
  have h₄ : ε ≤ slabWidth ε := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]


private theorem sqrt_distortion {a c K : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : |a^2 - c^2| ≤ K) : |a - c| ≤ Real.sqrt K := by
  refine (Real.le_sqrt (abs_nonneg _) ((abs_nonneg _).trans h)).mpr ?_
  rw [sq_abs]
  rcases le_total a c with hl|hl
  · nlinarith only [(abs_le.mp h).1,mul_nonneg ha (sub_nonneg.mpr hl)]
  · nlinarith only [(abs_le.mp h).2,mul_nonneg hc (sub_nonneg.mpr hl)]

private def corrected (b : X → ℝ) (x : X) (u : WithLp 2 (ℝ × Y)) :=
  WithLp.toLp 2 (b x,u.snd)

private theorem correction_bound {x : X} {u : WithLp 2 (ℝ × ZeroSlab b p R ε)}
    (h : SlabMatch b p R ε x u) : dist (corrected b x u) u ≤ 3*slabWidth ε := by
  have he : dist (corrected b x u) u = |b x - u.fst| := by
    rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _),prod_dist_sq]
    change dist (b x) u.fst ^ 2 + dist u.snd u.snd ^ 2 = _
    simp only [Real.dist_eq,dist_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact he.trans_le h.2.1

private theorem match_distortion
    {x y : X} {u v : WithLp 2 (ℝ × ZeroSlab b p R ε)}
    (hx : SlabMatch b p R ε x u) (hy : SlabMatch b p R ε y v) :
    |dist x y - dist u v| ≤ productError R ε := by
  have h₁ := abs_le.mp (hx.2.2 y hy.1)
  have h₂ := abs_le.mp (hy.2.2 u.snd.val u.snd.property.1)
  rw [residual_comm b y u.snd.val,residual_comm b v.snd.val u.snd.val] at h₂
  have h₃ : (b u.snd.val - b v.snd.val)^2 ≤ 4*slabWidth ε ^ 2 := by
    have hh := (abs_sub _ _).trans (add_le_add u.snd.property.2 v.snd.property.2)
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    linarith only [hh']
  have h₄ : |dist x y - dist (corrected b x u) (corrected b y v)| ≤
      Real.sqrt (2 * ((1+5*R)*ε) + 4*slabWidth ε ^ 2) := by
    apply sqrt_distortion dist_nonneg dist_nonneg
    rw [prod_dist_sq]
    change |dist x y ^ 2 - (dist (b x) (b y) ^ 2 + dist u.snd.val v.snd.val ^ 2)| ≤ _
    rw [Real.dist_eq,sq_abs,abs_le]
    unfold residual at h₁ h₂
    constructor <;> linarith only [h₁,h₂,h₃,sq_nonneg (b u.snd.val - b v.snd.val),
      sq_nonneg (slabWidth ε)]
  have h₅ := correction_bound hx
  have h₆ := correction_bound hy
  have hu := dist_triangle4 u (corrected b x u) (corrected b y v) v
  have hv := dist_triangle4 (corrected b x u) u v (corrected b y v)
  rw [dist_comm u (corrected b x u)] at hu
  rw [dist_comm v] at hv
  unfold productError
  rw [abs_le]
  constructor <;> linarith only [hu,hv,h₅,h₆,abs_le.mp h₄]

/-- Approximate translations give a pointed comparison of the two closed
balls. The error tends to zero at every fixed radius. The construction
works even when no radial geodesics have been chosen. -/
theorem product_approximation (hb : LipschitzWith 1 b) (hp : b p = 0)
    (hR : 0 ≤ R) (hε : 0 ≤ ε) (ht : HasApproxTranslations b p R ε) :
    ∃ C : X → WithLp 2 (ℝ × ZeroSlab b p R ε) → Prop,
      BallCorrespondence p (slabOrigin hp hR hε) R (productError R ε) C ∧
      ∀ x u, C x u → |b x - u.fst| ≤ 3*slabWidth ε := by
  refine ⟨SlabMatch b p R ε,⟨?_,match_left hb hp hR hε ht,match_right hb hp hR hε ht,
    fun hx hy => match_distortion hx hy⟩,fun _ _ h => h.2.1⟩
  exact match_self hR hε (slabOrigin hp hR hε).snd 0 (by
    rw [abs_zero]
    exact width_nonneg hε)

end CheegerColding
