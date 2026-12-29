import CheegerColding.BlowDownBasic
import CheegerColding.FullRank
import CheegerColding.FlatSplitting

/-!
# Splitting a line in a residual factor

A Euclidean product which occurs as a limit splits along each line.
The residual factor need not itself be given as a smooth limit. A line
in the factor has a height function independent of the first coordinate,
and its metric translations preserve the coordinate slices.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

universe v
variable {E : Type*} {T : Type v} [MetricSpace E] [MetricSpace T] {a : E} {l : ℝ → T}

/-- Recover the full translation identity from the first coordinate
of the splitting isometry. -/
theorem translations_of_splitting {Z : Type*} [MetricSpace Z] {b : Z → ℝ}
    (e : Z ≃ᵢ WithLp 2 (ℝ × ZeroLevel b)) (he : ∀ z, (e z).fst = b z) :
    HasTranslations b := by
  intro x t
  let z := e.symm (WithLp.toLp 2 ((e x).fst+t,(e x).snd))
  refine ⟨z,?_,fun y => ?_⟩
  · unfold z
    rw [← he,e.apply_symm_apply,← he]
    rfl
  · unfold z
    rw [← e.dist_eq,← e.dist_eq x y,e.apply_symm_apply,prod_dist_sq,prod_dist_sq]
    change dist ((e x).fst+t) (e y).fst ^ 2 + dist (e x).snd (e y).snd ^ 2 = _
    rw [he,he,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
    ring

/-- A translation of a height depending only on the second coordinate
cannot change the first coordinate. -/
theorem translations_on_factor {b : WithLp 2 (E × T) → ℝ} (h : HasTranslations b)
    (a : E) (hb : ∀ z, b z = b (WithLp.toLp 2 (a,z.snd))) :
    HasTranslations (fun x => b (WithLp.toLp 2 (a,x))) := by
  intro x t
  obtain ⟨z,hz,hd⟩ := h (WithLp.toLp 2 (a,x)) t
  have hd' (c : E) (y : T) : dist z.fst c ^ 2 + dist z.snd y ^ 2 =
      dist a c ^ 2 + dist x y ^ 2 +
        2*t*(b (WithLp.toLp 2 (a,x)) - b (WithLp.toLp 2 (a,y))) + t^2 := by
    have ht := hd (WithLp.toLp 2 (c,y))
    rw [prod_dist_sq,prod_dist_sq,hb (WithLp.toLp 2 (c,y))] at ht
    exact ht
  have he : dist z.fst a ^ 2 = 0 := by
    have h₁ := hd' a x
    have h₂ := hd' z.fst x
    rw [dist_self a] at h₁
    rw [dist_self z.fst,dist_comm a z.fst] at h₂
    linarith only [h₁,h₂]
  refine ⟨z.snd,(hb z).symm.trans hz,fun y => ?_⟩
  simpa only [he,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add] using hd' a y

theorem second_isometry (a : E) : Isometry (fun x : T => WithLp.toLp 2 (a,x)) :=
  Isometry.of_dist_eq (factor_dist a)

/-- The quadratic distance formula along a split line determines its
height from distances at times zero and one. -/
theorem second_height (h : SplitsLines (WithLp 2 (E × T))) (a : E) (hl : Isometry l)
    (z : WithLp 2 (E × T)) :
    busemann (fun t => WithLp.toLp 2 (a,l t)) z =
      busemann (fun t => WithLp.toLp 2 (a,l t)) (WithLp.toLp 2 (a,z.snd)) := by
  let γ := fun t => WithLp.toLp 2 (a,l t)
  have hγ : Isometry γ := (second_isometry a).comp hl
  have h₁ := h.line_formula hγ z 1
  have h₂ := h.line_formula hγ (WithLp.toLp 2 (a,z.snd)) 1
  rw [prod_dist_sq,prod_dist_sq] at h₁ h₂
  change dist z.fst a ^ 2 + dist z.snd (l 1) ^ 2 =
    dist z.fst a ^ 2 + dist z.snd (l 0) ^ 2 + 1^2 - 2*1*busemann γ z at h₁
  change dist a a ^ 2 + dist z.snd (l 1) ^ 2 =
    dist a a ^ 2 + dist z.snd (l 0) ^ 2 + 1^2 - 2*1*busemann γ (WithLp.toLp 2 (a,z.snd)) at h₂
  change busemann γ z = busemann γ _
  linarith only [h₁,h₂]

theorem split_factor [ProperSpace T] (h : SplitsLines (WithLp 2 (E × T)))
    (a : E) (hl : Isometry l) :
    ∃ (Y : Type v) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y)
      (e : T ≃ᵢ WithLp 2 (ℝ × Y)), e (l 0) = WithLp.toLp 2 (0,y) := by
  let γ := fun t => WithLp.toLp 2 (a,l t)
  have hγ : Isometry γ := (second_isometry a).comp hl
  obtain ⟨e,he⟩ := h γ hγ
  let b : T → ℝ := fun x => busemann γ (WithLp.toLp 2 (a,x))
  have hb : HasTranslations b :=
    translations_on_factor (translations_of_splitting e he) a (second_height h a hl)
  have hc : Continuous b := (busemann_lipschitz hγ).continuous.comp
    (second_isometry a).continuous
  have hz : b (l 0) = 0 := busemann_line hγ 0
  have hp : ProperSpace (ZeroLevel b) := ProperSpace.of_isClosed (isClosed_eq hc continuous_const)
  obtain ⟨f,_,hf⟩ := pointed_splitting_of_translations hb
  exact ⟨ZeroLevel b,inferInstance,hp,⟨l 0,hz⟩,f,hf ⟨l 0,hz⟩⟩

end CheegerColding.BlowDown
