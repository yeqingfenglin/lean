import CheegerColding.PointedLimit
import Mathlib.Tactic.Linarith

/-!
# Radial images and compact control of interpolation errors

The radial image contains all possible intermediate points. Compactness
keeps approximate intermediate points inside any prescribed open
neighborhood of the image, uniformly over a neighborhood of the initial
compact set. No uniqueness of geodesics is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {x y z p : Y} {t R : ℝ} {A U : Set Y}

def radialImage (p : Y) (t : ℝ) (A : Set Y) : Set Y :=
  {y | ∃ x ∈ A, dist x y = (1-t)*dist x p ∧ dist y p = t*dist x p}

def interpolationError (p : Y) (t : ℝ) (x y : Y) : ℝ :=
  |dist x y - (1-t)*dist x p| + |dist y p - t*dist x p|

theorem interpolationError_zero :
    interpolationError p t x y = 0 ↔
      dist x y = (1-t)*dist x p ∧ dist y p = t*dist x p := by
  rw [interpolationError,add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero,abs_eq_zero,sub_eq_zero,sub_eq_zero]

theorem continuous_interpolationError (p : Y) (t : ℝ) :
    Continuous (fun q : Y × Y => interpolationError p t q.1 q.2) := by
  unfold interpolationError
  fun_prop

theorem radialImage_subset (ht : 0 ≤ t) (hA : A ⊆ closedBall p R) :
    radialImage p t A ⊆ closedBall p (t*R) := by
  rintro y ⟨x,hx,_,hy⟩
  exact mem_closedBall.mpr (hy.trans_le (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hA hx)) ht))

theorem compact_radialImage [ProperSpace Y] (p : Y) (ht : 0 ≤ t) (hA : IsCompact A) :
    IsCompact (radialImage p t A) := by
  obtain ⟨R,hR⟩ := hA.isBounded.subset_closedBall p
  let E := {q : Y × Y | interpolationError p t q.1 q.2 = 0}
  have hE : IsClosed E := isClosed_eq (continuous_interpolationError p t) continuous_const
  have heq : radialImage p t A = Prod.snd '' ((A ×ˢ closedBall p (t*R)) ∩ E) := by
    ext y
    constructor
    · intro hy
      have hy' := radialImage_subset ht hR hy
      obtain ⟨x,hx,hh⟩ := hy
      exact ⟨(x,y),⟨⟨hx,hy'⟩,interpolationError_zero.mpr hh⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨⟨hx,_⟩,he⟩,rfl⟩
      exact ⟨x,hx,interpolationError_zero.mp he⟩
  rw [heq]
  exact ((hA.prod (isCompact_closedBall _ _)).inter_right hE).image continuous_snd

private theorem error_gap {B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (hd : Disjoint (radialImage p t A) B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, ∀ y ∈ B, ε < interpolationError p t x y := by
  rcases (A ×ˢ B).eq_empty_or_nonempty with hem | hne
  · refine ⟨1,zero_lt_one,fun x hx y hy => ?_⟩
    exact ((Set.notMem_empty (x,y)) (hem ▸ (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩))).elim
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmin⟩ := (hA.prod hB).exists_isMinOn hne
    (continuous_interpolationError p t).continuousOn
  have hpos : 0 < interpolationError p t x y := by
    refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm ?_)
    intro he
    exact disjoint_left.mp hd ⟨x,hx,interpolationError_zero.mp he⟩ hy
  exact ⟨_,half_pos hpos,fun a ha b hb => (half_lt_self hpos).trans_le
    (hmin (show (a,b) ∈ A ×ˢ B from ⟨ha,hb⟩))⟩

theorem radialImage_stability [ProperSpace Y]
    (hA : IsCompact A) (ha : A ⊆ ball p R) (hU : IsOpen U) (hu : radialImage p t A ⊆ U) :
    ∃ (V : Set Y) (ε : ℝ), IsOpen V ∧ A ⊆ V ∧ V ⊆ ball p R ∧ 0 < ε ∧
      ∀ x ∈ V, ∀ y ∈ closedBall p (R+2), interpolationError p t x y ≤ ε → y ∈ U := by
  let B := closedBall p (R+2) \ U
  have hB : IsCompact B := (isCompact_closedBall _ _).diff hU
  obtain ⟨ε,he,hgap⟩ := error_gap hA hB
    (show Disjoint (radialImage p t A) B from disjoint_left.mpr fun _ hx hy => hy.2 (hu hx))
  let bad := Prod.fst '' ((closedBall p R ×ˢ B) ∩
    {q : Y × Y | interpolationError p t q.1 q.2 ≤ ε})
  have hc : IsCompact bad := (((isCompact_closedBall p R).prod hB).inter_right
    (isClosed_le (continuous_interpolationError p t) continuous_const)).image continuous_fst
  refine ⟨ball p R \ bad,ε,isOpen_ball.sdiff hc.isClosed,?_,sdiff_subset,he,?_⟩
  · intro x hx
    refine ⟨ha hx,?_⟩
    rintro ⟨⟨a,b⟩,⟨⟨_,hb⟩,hab⟩,rfl⟩
    exact not_lt_of_ge hab (hgap a hx b hb)
  · intro x hx y hy hxy
    by_contra hny
    exact hx.2 ⟨(x,y),⟨⟨ball_subset_closedBall hx.1,hy,hny⟩,hxy⟩,rfl⟩

end CheegerColding
