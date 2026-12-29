import CheegerColding.IsolatedZero
import CheegerColding.FiberRegular

/-!
# A local degree obstruction without orientability

If a ray from a regular value misses the image of the boundary,
the value cannot have just one preimage. Smoothness is needed only
in a neighborhood of that preimage.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

open Module
open scoped ContDiff Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ,E) ∞ X]
  [FiniteDimensional ℝ V] [LocallyCompactSpace X]
  [SigmaCompactSpace X] {F H : X → ℝ × V} {K : Set X} {p : X}

theorem no_simple_zero (hd : finrank ℝ E = finrank ℝ V + 1)
    (hK : IsCompact K) (hp : p ∈ interior K) (hF : Continuous F)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ × V) ∞ H) (hl : F =ᶠ[𝓝 p] H)
    (hin : Function.Injective (fderiv ℝ (H ∘ (chartAt E p).symm) (chartAt E p p)))
    (hz : F p = (0,0)) (hu : ∀ x ∈ K, F x = (0,0) → x = p)
    (hb : ∀ x ∈ K, (F x).2 = 0 → 0 ≤ (F x).1 → x ∈ interior K) : False := by
  let c := chartAt E p
  have hps : p ∈ c.source := mem_chart_source E p
  let D := fderiv ℝ (H ∘ c.symm) (c p)
  have hdim : finrank ℝ E = finrank ℝ (ℝ × V) := by rw [finrank_prod,finrank_self,hd,add_comm]
  have hs : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := D.toLinearMap)).mp hin
  have hD := (smooth_in_chart hH (c.map_source hps)).hasStrictFDerivAt (by decide)
  obtain ⟨e,he,he'⟩ := chart_inverse hps hD ⟨hin,hs⟩
  have ht : TransverseAt E (Prod.snd ∘ H) p := by
    refine Or.inr ⟨p,hps,?_⟩
    change Function.Surjective (fderiv ℝ (fun x => ((H ∘ c.symm) x).2) (c p))
    rw [hD.snd.hasFDerivAt.fderiv]
    intro y
    obtain ⟨u,hu⟩ := hs (0,y)
    exact ⟨u,congrArg Prod.snd hu⟩
  let Z := {x | (F x).1 = 0} ∪ ({x | 0 ≤ (F x).1} ∩ (interior K)ᶜ)
  have hZ : IsClosed Z := (isClosed_eq hF.fst continuous_const).union
    ((isClosed_le continuous_const hF.fst).inter isOpen_interior.isClosed_compl)
  have hi : ∀ x ∈ K, x ∈ Z → (F x).2 = 0 → x = p := by
    rintro x hx (hx' | hx') h₂
    · exact hu x hx (Prod.ext hx' h₂)
    · exact (hx'.2 (hb x hx h₂ hx'.1)).elim
  obtain ⟨G,hG,heg,hreg,hunique⟩ := isolate_transverse hK hF.snd
    ((ContinuousLinearMap.snd ℝ ℝ V).contMDiff.comp hH)
    (hl.fun_comp Prod.snd) ht hZ hi
  let S := K ∩ ({x | G x = 0} ∩ {x | 0 ≤ (F x).1})
  have hS : IsCompact S := hK.inter_right ((isClosed_eq hG.continuous continuous_const).inter
    (isClosed_le continuous_const hF.fst))
  have hpS : p ∈ S := ⟨interior_subset hp,by change G p = 0; rw [heg.eq_of_nhds]; simp [hz],by simp [hz]⟩
  apply single_ray_impossible (V := V) hS hpS
  · apply straightAt_of_eventually e he
    · rw [he',Function.comp_apply,Function.comp_apply,c.left_inv hps,← hl.eq_of_nhds,hz]
    · filter_upwards [mem_interior_iff_mem_nhds.mp hp,c.open_source.eventually_mem hps,
        hl,heg] with y hy hy' h₁ h₂
      rw [he',Function.comp_apply,Function.comp_apply,c.left_inv hy',← h₁]
      change (y ∈ K ∧ G y = 0 ∧ 0 ≤ (F y).1) ↔ _
      simp only [hy,true_and,h₂,mem_Ici]
  · rintro x ⟨hx,hx',hx''⟩ hne
    have hxI : x ∈ interior K := by
      by_contra hn
      exact hne (hunique x hx (Or.inr ⟨hx'',hn⟩) hx')
    have hpos : 0 < (F x).1 := hx''.lt_of_ne fun heq =>
      hne (hunique x hx (Or.inl heq.symm) hx')
    apply straight_regular hd hG hx' (hreg x hx)
    filter_upwards [mem_interior_iff_mem_nhds.mp hxI,
      hF.fst.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hy'
    exact ⟨fun hh => hh.2.1,fun hh => ⟨hy,hh,le_of_lt hy'⟩⟩

end CheegerColding.Parity