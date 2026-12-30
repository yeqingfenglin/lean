import KahlerRigidity.UniformEulerProps

/-!
# Lifting finite product rules through the growth filtration

The images at any fixed stage form a decreasing sequence of subspaces.
After stabilization each element can be lifted to arbitrary order, so a
compatible sequence can be chosen without uniform bounds on the lifts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

/-- A product rule which can be extended through any finite order. -/
def Stable (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) (L : Module.End ℂ (X → ℂ)) : Prop :=
  Good A p d L ∧ ∀ k, ∃ T, Good A p k T ∧ ∀ f ∈ growthSpace A p d, T f = L f

theorem stabilizes (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ)
    [FiniteDimensional ℂ (growthSpace A p d)] :
    ∃ k : ℕ, d ≤ k ∧ ∀ L, Good A p k L → Stable A p d L := by
  classical
  have hex : ∃ r : ℕ, ∃ j, Module.finrank ℂ (image A p d j) = r :=
    ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩ := Nat.find_spec hex
  have hd : d ≤ d+j := Nat.le_add_right _ _
  refine ⟨d+j,hd,fun L hL => ⟨hL.mono hd,fun k => ?_⟩⟩
  let M := act A p d ⟨L,(hL.mono hd).1⟩
  have hm : M ∈ image A p d j := ⟨L,hL,fun _ => rfl⟩
  have he : image A p d j = image A p d (j+k) := by
    symm
    refine Submodule.eq_of_le_of_finrank_le (K := ℂ) (V := Module.End ℂ (growthSpace A p d))
      (S₁ := image A p d (j+k)) (S₂ := image A p d j) ?_ ?_
    · exact image_anti A p d (Nat.le_add_right j k)
    rw [hj]
    exact Nat.find_min' hex ⟨j+k,rfl⟩
  rw [he] at hm
  obtain ⟨T,hT,ht⟩ := hm
  exact ⟨T,hT.mono (by omega),fun f hf => ht ⟨f,hf⟩⟩

theorem stable_sequence (hfin : ∀ k, FiniteDimensional ℂ (growthSpace A p k))
    (hL : Stable A p d L) :
    ∃ T : ℕ → Module.End ℂ (X → ℂ), T 0 = L ∧ (∀ i, Good A p (d+i) (T i)) ∧
      ∀ i j, i ≤ j → ∀ f ∈ growthSpace A p (d+i), T j f = T i f := by
  classical
  let S (i : ℕ) := {T : Module.End ℂ (X → ℂ) // Stable A p (d+i) T}
  have step (i : ℕ) (T : S i) : ∃ U : S (i+1),
      ∀ f ∈ growthSpace A p (d+i), U.val f = T.val f := by
    let _ := hfin (d+(i+1))
    obtain ⟨k,_,hk⟩ := stabilizes A p (d+(i+1))
    obtain ⟨U,hU,ht⟩ := T.property.2 k
    exact ⟨⟨U,hk U hU⟩,ht⟩
  choose stepMap hstepMap using step
  let T : ∀ i, S i := Nat.rec ⟨L,hL⟩ stepMap
  refine ⟨fun i => (T i).val,rfl,fun i => (T i).property.1,?_⟩
  intro i j hij f hf
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    exact (hstepMap j (T j) f (mono (Nat.add_le_add_left h d) hf)).trans ih

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

/-- Glue a coherent sequence of truncations into an ambient linear operator. -/
theorem glue {T : ℕ → Module.End ℂ (X → ℂ)}
    (he : ∀ i j, i ≤ j → ∀ f ∈ O n p (d+i), T j f = T i f) :
    ∃ L : Module.End ℂ (X → ℂ), ∀ i, ∀ f ∈ O n p (d+i), L f = T i f := by
  classical
  let P := (polys n p).toSubmodule
  have hp (f : P) : ∃ i, f.val ∈ O n p (d+i) := by
    obtain ⟨i,hi⟩ := f.property
    exact ⟨i,mono (Nat.le_add_left i d) hi⟩
  choose level hlevel using hp
  let F := fun f : P => T (level f) f.val
  have agree (f : P) (i : ℕ) (hi : f.val ∈ O n p (d+i)) : F f = T i f.val := by
    rcases le_total i (level f) with h|h
    · exact he _ _ h _ hi
    · exact (he _ _ h _ (hlevel f)).symm
  let G : P →ₗ[ℂ] (X → ℂ) :=
    { toFun := F
      map_add' := by
        intro f g
        let i := max (level f) (level g)
        have hf : f.val ∈ O n p (d+i) :=
          mono (Nat.add_le_add_left (le_max_left _ _) d) (hlevel f)
        have hg : g.val ∈ O n p (d+i) :=
          mono (Nat.add_le_add_left (le_max_right _ _) d) (hlevel g)
        rw [agree f i hf,agree g i hg,agree (f+g) i ((O n p (d+i)).add_mem hf hg)]
        exact map_add _ _ _
      map_smul' := by
        intro c f
        rw [agree (c • f) (level f) ((O n p _).smul_mem c (hlevel f))]
        exact map_smul _ _ _ }
  obtain ⟨L,hL⟩ := G.exists_extend
  refine ⟨L,fun i f hf => ?_⟩
  let g : P := ⟨f,d+i,hf⟩
  exact (DFunLike.congr_fun hL g).trans (agree g i hf)

/-- It suffices to construct a positive product rule separately on each finite stage. -/
theorem preserving_of_finite (hfin : ∀ k, FiniteDimensional ℂ (O n p k))
    (h : ∀ k, ∃ L, Good (holomorphicAlgebra n) p k L ∧ Positive (holomorphicAlgebra n) p k L)
    (e : ℕ) :
    ∃ L, Preserving n p L ∧ Positive (holomorphicAlgebra n) p e L := by
  let _ : FiniteDimensional ℂ (growthSpace (holomorphicAlgebra n) p e) := hfin e
  obtain ⟨k,hek,hk⟩ := stabilizes (holomorphicAlgebra n) p e
  obtain ⟨U,hU,hpos⟩ := h k
  obtain ⟨T,h₀,hT,he⟩ := stable_sequence hfin (hk U hU)
  obtain ⟨L,hL⟩ := glue (n:=n) he
  refine ⟨L,⟨?_,?_⟩,?_⟩
  · intro i f hf
    have h : i ≤ e+i := Nat.le_add_left i e
    rw [hL i f (mono h hf)]
    exact maps ((hT i).mono h).1 f hf
  · rintro f ⟨i,hf⟩ g ⟨j,hg⟩
    have hf' : f ∈ O n p (e+(i+j)) := mono (by omega) hf
    have hg' : g ∈ O n p (e+(i+j)) := mono (by omega) hg
    have hfg : f*g ∈ O n p (e+(i+j)) := mono (Nat.le_add_left _ _) (growth_product hf hg)
    rw [hL _ f hf',hL _ g hg',hL _ _ hfg]
    exact (hT _).2 f hf' g hg' hfg
  · rintro μ f hf hn ⟨c,hc⟩
    apply hpos μ f (mono hek hf) hn
    refine ⟨c,fun x => ?_⟩
    rw [←h₀,←hL 0 f hf]
    exact hc x

end KahlerRigidity.UniformEuler
