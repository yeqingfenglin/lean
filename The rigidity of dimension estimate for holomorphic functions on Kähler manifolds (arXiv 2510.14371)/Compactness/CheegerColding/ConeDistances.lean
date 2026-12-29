import CheegerColding.RadialModel
import CheegerColding.BusemannLine

/-!
# Two independent distances in a radial cone

A chord of length less than two between distinct directions misses
the vertex. Interpolation on each radius over this chord realizes
an open set of pairs of distances to the vertex and one endpoint.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Z : Type*} [MetricSpace Z] {o u v : Z} {s b : ℝ}

theorem RadialCone.realize_distances (h : RadialCone o) (hs : HasSegments Z)
    (hu : dist o u = 1) (hv : dist o v = 1)
    (hs₀ : 0 < s) (hs₁ : s < 1 - dist u v/2)
    (hb : 0 < b) (hl : (1-s)^2 < b^2) (hr : b^2 < (1-s)^2 + s * dist u v ^ 2) :
    ∃ y : Z, dist o y = s ∧ dist u y = b := by
  obtain ⟨γ,h₀,h₁,hγ⟩ := hs.unit_speed u v
  let D := dist u v
  have hD : 0 ≤ D := dist_nonneg
  have hcont : ContinuousOn γ (Icc 0 D) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (hγ x hx y hy).le
  have hd (t : ℝ) (ht : t ∈ Icc 0 D) : s < dist o (γ t) := by
    have ha := hγ 0 ⟨le_rfl,hD⟩ t ht
    have hh := hγ D ⟨hD,le_rfl⟩ t ht
    rw [h₀,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at ha
    rw [show γ D = v from h₁,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hh
    change s < 1-D/2 at hs₁
    linarith only [hs₁,ha,hh,hu,hv,dist_triangle_right o u (γ t),dist_triangle_right o v (γ t)]
  let f (t : ℝ) := coneChord (s/dist o (γ t)) (dist o (γ t)) (dist o u) (dist u (γ t))
  have hf : ContinuousOn f (Icc 0 D) := by
    have hd' : ContinuousOn (fun t => dist o (γ t)) (Icc 0 D) := by fun_prop
    have hdiv : ContinuousOn (fun t => s / dist o (γ t)) (Icc 0 D) :=
      continuousOn_const.div hd'
        (fun t ht => (hs₀.trans (hd t ht)).ne')
    unfold f coneChord
    fun_prop
  have hleft : f 0 = (1-s)^2 := by
    unfold f coneChord
    rw [h₀,hu,dist_self,div_one]
    ring
  have hright : f D = (1-s)^2 + s*dist u v^2 := by
    unfold f coneChord
    rw [show γ D = v from h₁,hv,hu,div_one]
    ring
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hD hf
    (show b^2 ∈ Icc (f 0) (f D) by rw [hleft,hright]; exact ⟨hl.le,hr.le⟩)
  obtain ⟨σ,hσ₀,hσ₁,hσ⟩ := hs.unit_speed o (γ t)
  have hp := hs₀.trans (hd t ht)
  have hs' : s ∈ Icc 0 (dist o (γ t)) := ⟨hs₀.le,(hd t ht).le⟩
  have he₁ := hσ 0 ⟨le_rfl,hp.le⟩ s hs'
  have he₂ := hσ s hs' _ ⟨hp.le,le_rfl⟩
  rw [hσ₀,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hs₀] at he₁
  rw [hσ₁,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs'.2)] at he₂
  refine ⟨σ s,he₁,(sq_eq_sq₀ dist_nonneg hb.le).mp ?_⟩
  exact (h.cosine (γ t) (σ s) u (s/dist o (γ t)) (div_nonneg hs₀.le hp.le)
    ((div_le_one hp).mpr hs'.2) (by rw [he₁,div_mul_cancel₀ _ hp.ne'])
    (by rw [he₂,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']; ring)).trans he

theorem RadialCone.distance_interior (h : RadialCone o) (hs : HasSegments Z)
    (hu : dist o u = 1) (hv : dist o v = 1) (hne : u ≠ v) (hshort : dist u v < 2) :
    (interior (range (fun y => (dist o y,dist u y)))).Nonempty := by
  let D := dist u v
  have hp : 0 < D := dist_pos.mpr hne
  let U := {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < 1-D/2) ∧ 0 < p.2 ∧
    (1-p.1)^2 < p.2^2 ∧ p.2^2 < (1-p.1)^2 + p.1 * D^2}
  have ho : IsOpen U := by
    apply IsOpen.inter
    · exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    · apply IsOpen.inter
      · exact isOpen_lt continuous_const continuous_snd
      · have h₁ : Continuous (fun p : ℝ × ℝ => (1-p.1)^2) := by fun_prop
        have h₂ : Continuous (fun p : ℝ × ℝ => p.2^2) := by fun_prop
        have h₃ : Continuous (fun p : ℝ × ℝ => (1-p.1)^2 + p.1*D^2) := by fun_prop
        exact (isOpen_lt h₁ h₂).inter (isOpen_lt h₂ h₃)
  have hsub : U ⊆ range (fun y => (dist o y,dist u y)) := by
    rintro ⟨s,b⟩ ⟨⟨hs₀,hs₁⟩,hb,hl,hr⟩
    obtain ⟨y,hy,hy'⟩ := h.realize_distances hs hu hv hs₀ hs₁ hb hl hr
    exact ⟨y,Prod.ext hy hy'⟩
  have hd : 0 < 1-D/2 := by unfold D; linarith
  let a := (1-D/2)/2
  have ha : 0 < a := half_pos hd
  have hg := mul_pos ha (pow_pos hp 2)
  have hb : 0 < (1-a)^2+a*D^2/2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (half_pos hg)
  refine ⟨(a,Real.sqrt ((1-a)^2+a*D^2/2)),interior_maximal hsub ho
    ⟨⟨ha,half_lt_self hd⟩,Real.sqrt_pos.mpr hb,?_,?_⟩⟩ <;>
    dsimp only <;> rw [Real.sq_sqrt hb.le] <;> linarith only [hg]

end CheegerColding