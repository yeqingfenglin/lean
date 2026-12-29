import CheegerColding.FlatTranslations

/-!
# Every embedded Euclidean flat splits off

Nearest-point projection satisfies an exact Pythagorean identity.
To change base points, translate along the line joining their images
in the flat. The line formula and projection cancel the cross term
against the change in squared base distance.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {γ : ℝ → Y}

theorem SplitsLines.translate (h : SplitsLines Y) (hγ : Isometry γ)
    (x : Y) (t : ℝ) : ∃ z : Y, ∀ y : Y,
      dist z y ^ 2 = dist x y ^ 2 + 2*t*(busemann γ x - busemann γ y) + t^2 := by
  obtain ⟨e,he⟩ := h γ hγ
  refine ⟨e.symm (WithLp.toLp 2 ((e x).fst + t,(e x).snd)),fun y => ?_⟩
  rw [← e.dist_eq,← e.dist_eq x y,e.apply_symm_apply,prod_dist_sq,prod_dist_sq]
  change dist ((e x).fst + t) (e y).fst ^ 2 + dist (e x).snd (e y).snd ^ 2 = _
  rw [he,he,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Y} {π : Y → E}

theorem SplitsLines.flat_translations (h : SplitsLines Y) (hf : Isometry f)
    (hp : ∀ x : Y, ∀ a : E, dist x (f (π x)) ≤ dist x (f a)) : HasFlatTranslations π := by
  have hfπ (v : E) : π (f v) = v :=
    hf.injective (dist_eq_zero.mp (by
      rw [dist_comm]
      exact le_antisymm ((hp (f v) v).trans (dist_self _).le) dist_nonneg))
  have hproj (x : Y) (a : E) : dist x (f a) ^ 2 =
      dist x (f (π x)) ^ 2 + dist (π x) a ^ 2 := by
    rw [h.projection hf (hp x), hf.dist_eq]
  intro x a
  by_cases ha : a = π x
  · exact ⟨x,ha.symm,fun y => by rw [ha]; ring⟩
  obtain ⟨u,hu,h₀,ha'⟩ := isometric_affine_line ha
  have hγ := hf.comp hu
  have hz := h.height_zero_of_min hγ x (by
    intro t
    simpa only [Function.comp_apply,h₀] using hp x (u t))
  obtain ⟨z,hd⟩ := h.translate hγ x (dist (π x) a)
  have hid (y : Y) :
      dist z y ^ 2 = dist x y ^ 2 - dist (π x) (π y) ^ 2 + dist a (π y) ^ 2 := by
    have ht := h.line_formula hγ y (dist (π x) a)
    simp only [Function.comp_apply,h₀,ha'] at ht
    rw [hproj y a,hproj y (π x),dist_comm (π y) a,dist_comm (π y) (π x)] at ht
    rw [hd,hz]
    linarith only [ht]
  refine ⟨z,?_,hid⟩
  have h₁ := hid (f a)
  have h₂ := hid (f (π z))
  rw [hfπ,hproj x a,hproj z a,dist_self] at h₁
  rw [hfπ,hproj x (π z),dist_comm a (π z)] at h₂
  exact dist_eq_zero.mp (by nlinarith only [h₁,h₂])

theorem SplitsLines.flat_product [ProperSpace Y] [CompleteSpace E]
    (h : SplitsLines Y) (hf : Isometry f) :
    ∃ (π : Y → E) (e : Y ≃ᵢ WithLp 2 (E × FlatFiber π)) (z : FlatFiber π),
      ∀ a, e (f a) = WithLp.toLp 2 (a,z) := by
  have hx (x : Y) : ∃ a : E, ∀ b, dist x (f a) ≤ dist x (f b) := by
    obtain ⟨_,⟨a,rfl⟩,ha⟩ :=
      hf.isClosedEmbedding.isClosed_range.exists_infDist_eq_dist ⟨f 0,mem_range_self _⟩ x
    exact ⟨a,fun b => by rw [← ha]; exact infDist_le_dist_of_mem (mem_range_self b)⟩
  choose π hp using hx
  obtain ⟨e,he,_⟩ := (h.flat_translations hf hp).product
  have ha (a : E) : (e (f a)).fst = a := by
    rw [he]
    exact hf.injective (dist_eq_zero.mp (by
      rw [dist_comm]
      exact le_antisymm ((hp (f a) a).trans (dist_self _).le) dist_nonneg))
  refine ⟨π,e,(e (f 0)).snd,fun a => ?_⟩
  apply WithLp.ofLp_injective 2
  refine Prod.ext (ha a) ?_
  change (e (f a)).snd = (e (f 0)).snd
  have hb := prod_dist_sq (e (f a)) (e (f 0))
  rw [e.dist_eq,hf.dist_eq,ha,ha] at hb
  exact dist_eq_zero.mp (by nlinarith only [hb])

end CheegerColding