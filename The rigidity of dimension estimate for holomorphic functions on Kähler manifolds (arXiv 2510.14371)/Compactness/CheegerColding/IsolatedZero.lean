import CheegerColding.CompactTransverse

/-!
# A regular perturbation preserving an isolated intersection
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
  {G H : X → V} {K B C : Set X} {p : X}

omit [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [FiniteDimensional ℝ V] [LocallyCompactSpace X] in
theorem TransverseAt.congr (h : TransverseAt E G p) (he : H =ᶠ[𝓝 p] G) :
    TransverseAt E H p := by
  rcases h with h | ⟨a,hp,h⟩
  · exact Or.inl (he.eq_of_nhds ▸ h)
  · refine Or.inr ⟨a,hp,?_⟩
    let e := chartAt E a
    have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
      simpa only [e.left_inv hp] using (e.symm.continuousAt (e.map_source hp)).tendsto
    rw [(he.comp_tendsto ht).fderiv_eq]
    exact h

omit [ChartedSpace E X] [T2Space X] [LocallyCompactSpace X] [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem compact_zero_gap (hK : IsCompact K) (hG : Continuous G) (hn : ∀ x ∈ K, G x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ε < dist 0 (G x) := by
  have he : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ K, ε < dist 0 (G x) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact (isOpen_lt continuous_fst (continuous_const.dist (hG.comp continuous_snd))).eventually_mem
      (dist_pos.mpr (hn x hx).symm)
  exact ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ∀ x ∈ K, ε < dist 0 (G x)).exists

variable [SigmaCompactSpace X]

theorem isolate_transverse (hK : IsCompact K) (hG : Continuous G)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ H)
    (he : G =ᶠ[𝓝 p] H) (hr : TransverseAt E H p)
    {Z : Set X} (hZ : IsClosed Z) (huniq : ∀ x ∈ K, x ∈ Z → G x = 0 → x = p) :
    ∃ F : X → V, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ F ∧ F =ᶠ[𝓝 p] G ∧
      (∀ x ∈ K, TransverseAt E F x) ∧ ∀ x ∈ K, x ∈ Z → F x = 0 → x = p := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp (he.and (hr.near hH))
  obtain ⟨A,ha,hpa,haU⟩ := exists_compact_subset ho hp
  obtain ⟨C,hc,hpc,hca⟩ := exists_compact_subset isOpen_interior hpa
  obtain ⟨B,hb,hpb,hbc⟩ := exists_compact_subset isOpen_interior hpc
  obtain ⟨ε,hε,hgap⟩ := compact_zero_gap ((hK.inter_right hZ).diff
    (isOpen_interior (s := B))) hG (fun x hx hz => hx.2 (huniq x hx.1.1 hx.1.2 hz ▸ hpb))
  have hsm : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G U := by
    intro x hx
    exact ((hH x).congr_of_eventuallyEq (show G =ᶠ[𝓝 x] H from
      (ho.eventually_mem hx).mono fun _ hy => (hU hy).1)).contMDiffWithinAt
  obtain ⟨L,hl,hlg,_⟩ := hG.exists_contMDiff_approx_and_eqOn 𝓘(ℝ,E) ⊤
    (continuous_const (y := ε)) (fun _ => hε) ha.isClosed (ho.mem_nhdsSet.mpr haU) hsm
  have hlr : ∀ x ∈ C, TransverseAt E L x := by
    intro x hx
    have hxa := hca hx
    apply (hU (haU (interior_subset hxa))).2.congr
    filter_upwards [isOpen_interior.eventually_mem hxa] with y hy
    exact (hlg (interior_subset hy)).trans (hU (haU (interior_subset hy))).1
  obtain ⟨F,hF,hfl,hd,hfr⟩ := compact_transverse hK hG hb.isClosed hbc hc L.contMDiff
    (fun x _ => hl x) hlr
  have heq : EqOn F G B := hfl.trans (hlg.mono
    (fun _ h => interior_subset (hca (interior_subset (hbc h)))))
  refine ⟨F,hF,heq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hpb),hfr,?_⟩
  intro x hx hz hf
  by_cases h : x ∈ interior B
  · exact huniq x hx hz ((heq (interior_subset h)).symm.trans hf)
  · have h' := hd x hx
    rw [hf] at h'
    exact ((hgap x ⟨⟨hx,hz⟩,h⟩).asymm h').elim

end CheegerColding.Parity