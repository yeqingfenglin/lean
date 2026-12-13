import DiscRadial
import RadialClassification
import CriticalMT.DiscPohozaev

/-! # Smooth classification, uniqueness and normal derivative in all dimensions

Equality of two smooth representatives on the closed ball allows their
derivatives to be compared at boundary points by unique differentiability.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open KEBall CriticalMT CriticalMT.MeanField Metric Set
open scoped ContDiff RealInnerProductSpace

namespace PaperAudit

variable {n : ℕ} {Λ : ℝ}

theorem disc_classification {u : E 1 → ℝ} (hu : Solution Λ u) :
    0 < Λ ∧ Λ < criticalMass 1 ∧
    EqOn u (radialPotential 1 (parameter 1 Λ)) (closedUnitBall 1) :=
  disc_classification_of_radial hu (disc_radial hu)

theorem disc_unique {u v : E 1 → ℝ} (hu : Solution Λ u) (hv : Solution Λ v) :
    EqOn u v (closedUnitBall 1) :=
  (disc_classification hu).2.2.trans (disc_classification hv).2.2.symm

theorem smooth_classification {u : E n → ℝ} (hn : 0 < n) (hu : Solution Λ u) :
    0 < Λ ∧ Λ < criticalMass n ∧
    EqOn u (radialPotential n (parameter n Λ)) (closedUnitBall n) := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with he | h
  · subst n
    exact disc_classification hu
  exact classification h hu

theorem smooth_uniqueness {u v : E n → ℝ} (hn : 0 < n)
    (hu : Solution Λ u) (hv : Solution Λ v) : EqOn u v (closedUnitBall n) :=
  (smooth_classification hn hu).2.2.trans (smooth_classification hn hv).2.2.symm

/-- The unique solution is understood on the closed ball. Values of an
ambient smooth extension outside the ball are immaterial. -/
theorem smooth_existence_unique_iff (hn : 0 < n) :
    (∃ u : E n → ℝ, Solution Λ u ∧
        ∀ v, Solution Λ v → EqOn v u (closedUnitBall n)) ↔
      0 < Λ ∧ Λ < criticalMass n := by
  constructor
  · rintro ⟨u,hu,_⟩
    exact (existence_iff_of_pos hn).mp ⟨u,hu⟩
  intro h
  obtain ⟨u,hu⟩ := (existence_iff_of_pos hn).mpr h
  exact ⟨u,hu,fun _ hv => smooth_uniqueness hn hv hu⟩

/-- The normal derivative in the normalization of Proposition 4.2. -/
theorem smooth_boundary_normal {u : E n → ℝ} (hn : 0 < n) (hu : Solution Λ u) :
    ∀ x ∈ unitSphere n, fderiv ℝ u x x = Λ ^ (1 / (n : ℝ)) / Real.pi := by
  obtain ⟨hp,hlt,heq⟩ := smooth_classification hn hu
  let b := parameter n Λ
  let r := Λ ^ (1/(n:ℝ))
  let T := 2 * Real.pi * ((n:ℝ)+1)
  have hT : 0 < T := by unfold T; positivity
  have hr : 0 < r := by unfold r; positivity
  have hrn : r^n = Λ := by
    unfold r
    rw [one_div, Real.rpow_inv_natCast_pow hp.le hn.ne']
  have hrt : r < T := by
    by_contra! h
    exact hlt.not_ge ((pow_le_pow_left₀ hT.le h n).trans_eq hrn)
  have hb : 0 < b := div_pos hr (sub_pos.mpr hrt)
  have hm : T * b = r * (1 + b) := by
    change T * (r / (T-r)) = r * (1 + r / (T-r))
    field_simp [(sub_pos.mpr hrt).ne']
    ring
  have hd : UniqueDiffOn ℝ (closedUnitBall n) := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : E n) 1)
    change (interior (closedBall (0 : E n) 1)).Nonempty
    rw [interior_closedBall _ (by norm_num)]
    exact nonempty_ball.mpr (by norm_num)
  intro x hx
  have hxC : x ∈ closedUnitBall n := sphere_subset_closedBall hx
  have hDx := (hu.2.2.1.contDiffAt hxC).differentiableAt (by simp)
  have hDb := (smooth_radialPotential n hb).differentiable (by simp) x
  have he : fderivWithin ℝ u (closedUnitBall n) x =
      fderivWithin ℝ (radialPotential n b) (closedUnitBall n) x :=
    fderivWithin_congr heq (heq hxC)
  rw [fderivWithin_eq_fderiv (hd x hxC) hDx, fderivWithin_eq_fderiv (hd x hxC) hDb] at he
  have hD := (hasDerivAt_radialProfile n hb (sq_nonneg ‖x‖)).comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (radialPotential n b) _ x at hD
  rw [he, hD.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp hx, one_pow, radialSlopeProfile, mul_one]
  rw [two_smul, one_add_one_eq_two]
  change (((n : ℝ)+1) * b / (1+b)) * 2 = r / Real.pi
  unfold T at hm
  field_simp
  linarith only [hm]

theorem disc_boundary_normal {u : E 1 → ℝ} (hu : Solution Λ u) :
    ∀ x ∈ unitSphere 1, fderiv ℝ u x x = Λ / Real.pi := by
  simpa using smooth_boundary_normal (by decide : 0 < 1) hu

end PaperAudit

#print axioms PaperAudit.disc_classification
#print axioms PaperAudit.disc_unique
#print axioms PaperAudit.smooth_classification
#print axioms PaperAudit.smooth_uniqueness
#print axioms PaperAudit.smooth_existence_unique_iff
#print axioms PaperAudit.smooth_boundary_normal
#print axioms PaperAudit.disc_boundary_normal
