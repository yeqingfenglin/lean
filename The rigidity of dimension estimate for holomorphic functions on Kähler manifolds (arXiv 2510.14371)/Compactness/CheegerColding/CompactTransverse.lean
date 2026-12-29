import CheegerColding.BumpAffine

/-!
# Relative transversality on compact sets

Compact induction keeps an already regular compact subset at every
step. The perturbations vanish identically on a fixed closed set,
and the approximation error is tested against the original map.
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
  {G H : X → V} {K B C : Set X} {ε : ℝ}

theorem compact_transverse (hK : IsCompact K) (hG : Continuous G)
    (hB : IsClosed B) (hBC : B ⊆ interior C) (hC : IsCompact C)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ H)
    (hε : ∀ x ∈ K, dist (H x) (G x) < ε) (hreg : ∀ x ∈ C, TransverseAt E H x) :
    ∃ F : X → V, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ F ∧ EqOn F H B ∧
      (∀ x ∈ K, dist (F x) (G x) < ε) ∧ ∀ x ∈ K, TransverseAt E F x := by
  let Good (F : X → V) (S : Set X) :=
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ F ∧ EqOn F H B ∧ (∀ x ∈ K, dist (F x) (G x) < ε) ∧
      IsCompact S ∧ ∀ x ∈ S, TransverseAt E F x
  let Extend (U : Set X) := ∀ F S, Good F S → ∃ F' S', Good F' S' ∧ S ∪ U ⊆ S'
  have he : Extend (K \ interior C) := by
    refine (hK.diff isOpen_interior).induction_on (p := Extend) ?_ ?_ ?_ ?_
    · exact fun F S h => ⟨F,S,h,by simp⟩
    · intro U W hsub hw F S hf
      obtain ⟨F',S',hf',h'⟩ := hw F S hf
      exact ⟨F',S',hf',(union_subset_union_right _ hsub).trans h'⟩
    · intro U W hU hW F S hf
      obtain ⟨F₁,S₁,h₁,ha⟩ := hU F S hf
      obtain ⟨F₂,S₂,h₂,hb⟩ := hW F₁ S₁ h₁
      refine ⟨F₂,S₂,h₂,?_⟩
      rw [← union_assoc]
      exact (union_subset_union_left _ ha).trans hb
    · intro a ha
      have ha' : a ∈ Bᶜ := fun hb => ha.2 (hBC hb)
      obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport
        (I := 𝓘(ℝ,E)) a).mem_iff.mp (hB.isOpen_compl.mem_nhds ha')
      obtain ⟨W,hw,ho,haW⟩ := mem_nhds_iff.mp β.eventuallyEq_one
      obtain ⟨T,hT,haT,hTW⟩ := exists_compact_subset ho haW
      refine ⟨T,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp haT),?_⟩
      rintro F S ⟨hf,hfix,hd,hs,hr⟩
      have hsmall : ∀ᶠ q : AffineParams E V in 𝓝 0,
          ∀ x ∈ K, dist (perturb F β q x) (G x) < ε := by
        apply hK.eventually_forall_of_forall_eventually
        intro x hx
        have hc := (perturb_continuous hf β).dist (hG.comp continuous_snd)
        apply hc.continuousAt.eventually (gt_mem_nhds _)
        simpa [Function.uncurry] using hd x hx
      obtain ⟨q,hq,hr',hd'⟩ := (perturb_dense hf β).inter_nhds_nonempty
        ((perturb_stable hf β hs hr).and hsmall)
      refine ⟨perturb F β q,S ∪ T,⟨perturb_smooth hf β q,(perturb_eq β q hβ).trans hfix,
        hd',hs.union hT,?_⟩,Subset.rfl⟩
      rintro x (hx | hx)
      · exact hr' x hx
      · exact hq x (Filter.mem_of_superset (ho.mem_nhds (hTW hx)) hw)
  obtain ⟨F,S,⟨hf,hfix,hd,_,hr⟩,hsub⟩ :=
    he H C ⟨hH,fun _ _ => rfl,hε,hC,hreg⟩
  refine ⟨F,hf,hfix,hd,fun x hx => hr _ (hsub ?_)⟩
  by_cases h : x ∈ interior C
  · exact Or.inl (interior_subset h)
  · exact Or.inr ⟨hx,h⟩

end CheegerColding.Parity