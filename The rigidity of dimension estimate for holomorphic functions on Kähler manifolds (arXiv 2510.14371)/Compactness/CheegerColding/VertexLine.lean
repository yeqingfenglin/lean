import CheegerColding.Antipodal
import CheegerColding.FlatSplitting

/-!
# Complete lines between cone vertices

Extend beyond the first vertex on a ray from the second. The cosine
identity at the first vertex makes the two resulting unit directions
antipodal. Translations along a flat preserve the vertex property.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open Real

variable {Y : Type*} [MetricSpace Y] {o x : Y}

theorem RadialCone.line (h : RadialCone o) (h' : RadialCone x) (hx : x ≠ o) :
    ∃ γ : ℝ → Y, Isometry γ ∧ γ 0 = o ∧ γ (dist o x) = x := by
  obtain ⟨u,hu⟩ := h.exists_direction hx
  obtain ⟨σ,h₀,hx',hσ⟩ := h'.rays o hx.symm
  rw [dist_comm x o] at hx'
  let d := dist o x
  have hd : 0 < d := dist_pos.mpr hx.symm
  let v := σ (d+1)
  have hv : dist o v = 1 := by
    have ht := hσ d (d+1) hd.le (by positivity)
    rw [show σ d = o from hx',Real.dist_eq,show d-(d+1) = -1 by ring,abs_neg,abs_one] at ht
    exact ht
  have hxv : dist v x = d+1 := by
    have ht := hσ (d+1) 0 (by positivity) le_rfl
    rw [h₀,Real.dist_eq,sub_zero,abs_of_pos (by positivity)] at ht
    exact ht
  have ha : dist u v ^ 2 = 4 := by
    have ht := hu.dist_sq h.cosine v
    rw [hxv,hv,dist_comm v u] at ht
    change (d+1)^2 = (1-d)*1^2 + d*dist u v ^ 2 - d*(1-d) at ht
    exact mul_left_cancel₀ hd.ne' (by linarith only [ht] : d * dist u v ^ 2 = d*4)
  have hop : dist (⟨u,hu.unit⟩ : ConeLink h) ⟨v,hv⟩ = π := by
    change arccos (1-dist u v^2/2) = π
    rw [ha,show (1:ℝ)-4/2 = -1 by norm_num,arccos_neg_one]
  obtain ⟨γ,hγ,hγ₀,hγ₁,_⟩ := ConeLink.antipodal_line hop
  refine ⟨γ,hγ,hγ₀,OnRadius.unique (u := u) (r := d) ?_ hu h.cosine⟩
  refine ⟨hu.unit,?_,?_⟩
  · have hh := hγ.dist_eq 0 d
    rw [hγ₀,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hd] at hh
    exact hh
  · rw [← show γ 1 = u from hγ₁,hγ.dist_eq,Real.dist_eq]

theorem RadialCone.map {Z : Type*} [MetricSpace Z] (h : RadialCone o) (e : Y ≃ᵢ Z) :
    RadialCone (e o) := by
  constructor
  · intro x b y s hs hs' hb hx
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective b
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [e.dist_eq] at hb hx ⊢
    exact h.cosine x b y s hs hs' hb hx
  · intro z hz
    obtain ⟨x,rfl⟩ := e.surjective z
    obtain ⟨γ,h₀,hx,hγ⟩ := h.rays x (fun he => hz (congrArg e he))
    refine ⟨e ∘ γ,congrArg e h₀,by simp only [Function.comp_apply,e.dist_eq,hx],?_⟩
    intro s t hs ht
    exact (e.dist_eq _ _).trans (hγ s t hs ht)

theorem SplitsLines.vertex_on_flat [ProperSpace Y] (h : SplitsLines Y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → Y} (hf : Isometry f) (h₀ : RadialCone (f 0)) (a : E) : RadialCone (f a) := by
  obtain ⟨P,e,z,he⟩ := h.flat_product hf
  let F (b : E) (u : WithLp 2 (E × FlatFiber P)) := WithLp.toLp 2 (b+u.fst,u.snd)
  have hi : Isometry (F a) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq,prod_dist_sq]
    change dist (a+x.fst) (a+y.fst) ^ 2 + dist x.snd y.snd ^ 2 = _
    rw [dist_add_left]
  have hr (u) : F a (F (-a) u) = u := by simp [F]; rfl
  let g := IsometryEquiv.mk' (F a) (F (-a)) hr hi
  have hx : g (e (f 0)) = e (f a) := by
    rw [he,he]
    change WithLp.toLp 2 (a+(0:E),z) = _
    rw [add_zero]
  have ht := ((h₀.map e).map g).map e.symm
  rwa [hx,e.symm_apply_apply] at ht

end CheegerColding