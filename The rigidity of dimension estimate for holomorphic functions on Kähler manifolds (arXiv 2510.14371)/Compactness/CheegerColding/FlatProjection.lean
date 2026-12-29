import CheegerColding.Product
import CheegerColding.CompleteLines
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Projection onto a Euclidean flat in a space splitting along lines

A point outside a flat and its nearest point determine a normal line.
The splitting along that line embeds the entire flat in its zero level.
This avoids any curvature assumption on the residual factor.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {γ : ℝ → Y}

/-- A global product chart for each line, with the Busemann coordinate. -/
def SplitsLines (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ γ : ℝ → Y, Isometry γ →
    ∃ e : Y ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)), ∀ y, (e y).fst = busemann γ y

theorem SplitsLines.line_formula (h : SplitsLines Y) (hγ : Isometry γ) (x : Y) (t : ℝ) :
    dist x (γ t)^2 = dist x (γ 0)^2 + t^2 - 2*t*busemann γ x := by
  obtain ⟨e,he⟩ := h γ hγ
  have hs (u v : Y) :
      dist u v ^ 2 = (busemann γ u - busemann γ v)^2 + dist (e u).snd (e v).snd^2 := by
    rw [← e.dist_eq u v,prod_dist_sq,he,he,Real.dist_eq,sq_abs]
  have hz : (e (γ t)).snd = (e (γ 0)).snd := by
    have hh := hs (γ t) (γ 0)
    rw [hγ.dist_eq,Real.dist_eq,sq_abs,busemann_line hγ,busemann_line hγ] at hh
    exact dist_eq_zero.mp (by nlinarith only [hh])
  rw [hs,hs x (γ 0),hz,busemann_line hγ,busemann_line hγ]
  ring

theorem SplitsLines.height_zero_of_min (h : SplitsLines Y) (hγ : Isometry γ) (x : Y)
    (hmin : ∀ t : ℝ, dist x (γ 0) ≤ dist x (γ t)) : busemann γ x = 0 := by
  have hd := pow_le_pow_left₀ dist_nonneg (hmin (busemann γ x)) 2
  rw [h.line_formula hγ x (busemann γ x)] at hd
  nlinarith only [hd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Y}

theorem isometric_affine_line {a b : E} (hb : b ≠ a) :
    ∃ u : ℝ → E, Isometry u ∧ u 0 = a ∧ u (dist a b) = b := by
  let v := ‖b-a‖⁻¹ • (b-a)
  have hn : ‖b-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  refine ⟨fun t : ℝ => t • v + a,?_,by simp,?_⟩
  · apply Isometry.of_dist_eq
    intro s t
    rw [dist_add_right,dist_eq_norm,← sub_smul,norm_smul,hv,mul_one,dist_eq_norm]
  · change dist a b • v + a = b
    rw [dist_comm,dist_eq_norm]
    unfold v
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul,sub_add_cancel]

theorem SplitsLines.projection (h : SplitsLines Y) (hf : Isometry f)
    {a : E} {x : Y} (hmin : ∀ y : E, dist x (f a) ≤ dist x (f y)) (b : E) :
    dist x (f b) ^ 2 = dist x (f a) ^ 2 + dist (f a) (f b)^2 := by
  by_cases hb : b = a
  · simp [hb]
  obtain ⟨u,hu,h₀,hb'⟩ := isometric_affine_line hb
  have hs := hf.comp hu
  have hz := h.height_zero_of_min hs x (by
    intro t
    simpa only [Function.comp_apply,h₀] using hmin (u t))
  have he := h.line_formula hs x (dist a b)
  rw [hz,mul_zero,sub_zero] at he
  simpa only [Function.comp_apply,h₀,hb',hf.dist_eq] using he

theorem SplitsLines.normal [ProperSpace Y] [CompleteSpace E]
    (h : SplitsLines Y) (hl : HasCompleteLines Y) (hf : Isometry f)
    (hproper : ¬Function.Surjective f) :
    ∃ γ : ℝ → Y, Isometry γ ∧ ∀ y, busemann γ (f y) = 0 := by
  obtain ⟨x,hx⟩ := not_forall.mp hproper
  obtain ⟨_,⟨a,rfl⟩,ha⟩ :=
    hf.isClosedEmbedding.isClosed_range.exists_infDist_eq_dist ⟨f 0,mem_range_self _⟩ x
  have hmin (y : E) : dist x (f a) ≤ dist x (f y) := by
    rw [← ha]
    exact infDist_le_dist_of_mem (mem_range_self y)
  have hxa : x ≠ f a := fun he => hx ⟨a,he.symm⟩
  obtain ⟨γ,hγ,h₀,hd⟩ := hl (f a) x hxa
  refine ⟨γ,hγ,fun y => ?_⟩
  have he := h.line_formula hγ (f y) (dist (f a) x)
  rw [h₀,hd,dist_comm (f y) x,dist_comm (f y) (f a),dist_comm (f a) x,
    h.projection hf hmin] at he
  exact (mul_eq_zero.mp (show 2 * dist x (f a) * busemann γ (f y) = 0 from
    by linarith only [he])).resolve_left (mul_ne_zero two_ne_zero (dist_ne_zero.mpr hxa))

end CheegerColding
