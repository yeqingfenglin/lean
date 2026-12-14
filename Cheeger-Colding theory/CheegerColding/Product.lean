import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.Linarith

/-!
# Splitting from a squared-distance translation identity

The metric argument does not require uniqueness, continuity, or a group
law for the proposed translations. Translating each point to height zero
defines its projection. The distance identity gives an isometric embedding
and the translations from height zero give its inverse.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Squared distance in an arbitrary pair of metric spaces with the
Euclidean product metric. -/
theorem prod_dist_sq (x z : WithLp 2 (X × Y)) :
    dist x z ^ 2 = dist x.fst z.fst ^ 2 + dist x.snd z.snd ^ 2 := by
  have h : dist x z = Real.sqrt (dist x.fst z.fst ^ 2 + dist x.snd z.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal),
      Real.sqrt_eq_rpow]
    norm_num
  rw [h,Real.sq_sqrt (by positivity)]

/-- The zero fiber with the distance inherited from the ambient space. -/
abbrev ZeroLevel (b : X → ℝ) := {x : X // b x = 0}

/-- Each point can be translated through every signed amount in height.
The squared-distance formula is tested against the original space. -/
def HasTranslations (b : X → ℝ) : Prop :=
  ∀ (x : X) (t : ℝ), ∃ u : X, b u = b x + t ∧
    ∀ y, dist u y ^ 2 = dist x y ^ 2 + 2*t*(b x - b y) + t^2

/-- The product coordinates preserve height and fix the whole zero fiber. -/
theorem pointed_splitting_of_translations {b : X → ℝ} (ht : HasTranslations b) :
    ∃ e : X ≃ᵢ WithLp 2 (ℝ × ZeroLevel b), (∀ x, (e x).fst = b x) ∧
      ∀ z : ZeroLevel b, e z.val = WithLp.toLp 2 (0,z) := by
  choose T hb hd using ht
  let q (x : X) : ZeroLevel b := ⟨T x (-b x),by rw [hb,add_neg_cancel]⟩
  let f (x : X) := WithLp.toLp 2 (b x,q x)
  let g (z : WithLp 2 (ℝ × ZeroLevel b)) := T z.snd.val z.fst
  have hp (x : X) (z : ZeroLevel b) :
      dist (q x) z ^ 2 = dist x z.val ^ 2 - (b x)^2 := by
    change dist (T x (-b x)) z.val ^ 2 = _
    rw [hd,z.property]
    ring
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
    change dist (b x) (b y) ^ 2 + dist (q x) (q y) ^ 2 = _
    rw [hp,dist_comm x (q y).val,Real.dist_eq,sq_abs]
    change _ + (dist (T y (-b y)) x ^ 2 - _) = _
    rw [hd,dist_comm y x]
    ring
  have hr (z : WithLp 2 (ℝ × ZeroLevel b)) : f (g z) = z := by
    have hh : b (g z) = z.fst := by unfold g; rw [hb,z.snd.property,zero_add]
    apply WithLp.ofLp_injective 2
    refine Prod.ext hh ?_
    change q (g z) = z.snd
    rw [← dist_eq_zero,← sq_eq_zero_iff,hp,hh]
    unfold g
    rw [hd,dist_self]
    ring
  refine ⟨IsometryEquiv.mk' f g hr hi,fun x => rfl,?_⟩
  intro z
  change f z.val = _
  apply WithLp.ofLp_injective 2
  refine Prod.ext z.property ?_
  change q z.val = z
  rw [← dist_eq_zero,← sq_eq_zero_iff,hp,z.property,dist_self,sub_self]

/-- Exact translation identities suffice for an isometric product splitting. -/
theorem splitting_of_translations {b : X → ℝ} (ht : HasTranslations b) :
    ∃ e : X ≃ᵢ WithLp 2 (ℝ × ZeroLevel b), ∀ x, (e x).fst = b x := by
  obtain ⟨e,he,_⟩ := pointed_splitting_of_translations ht
  exact ⟨e,he⟩

end CheegerColding
