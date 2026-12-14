import LiuUniformization.Order
import Mathlib.Order.Interval.Set.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The real growth filtration of a finite-dimensional function space

The jumps of the growth filtration are distinguished by the ranks of
its subspaces. At each jump the complement of the preceding levels
has a uniform lower growth estimate, as required in Liu's Claim 6.1.
-/

noncomputable section
set_option autoImplicit false

open Filter Module Set

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X]

/-- Growth degrees realized by nonzero elements. -/
def growthDegrees (p : X) (V : Submodule ℂ (X → ℂ)) : Set ℝ :=
  {d | ∃ f ∈ V, f ≠ 0 ∧ sInf (exponents p f) = d}

/-- The filtration level at a real degree. Negative levels are zero. -/
def degreeLevel (p : X) (V : Submodule ℂ (X → ℂ)) (d : ℝ) : Submodule ℂ (X → ℂ) where
  carrier := {f | f ∈ V ∧ (f = 0 ∨ d ∈ exponents p f)}
  zero_mem' := ⟨V.zero_mem,Or.inl rfl⟩
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,h'⟩
    refine ⟨V.add_mem hf hg,?_⟩
    rcases h with rfl | ⟨hd,M,hM,hf'⟩
    · rwa [zero_add]
    rcases h' with rfl | ⟨_,N,hN,hg'⟩
    · rw [add_zero]
      exact Or.inr ⟨hd,M,hM,hf'⟩
    right
    refine ⟨hd,M+N,add_nonneg hM hN,fun y => ?_⟩
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf' y) (hg' y))
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    refine ⟨V.smul_mem c hf,?_⟩
    rcases h with rfl | ⟨hd,M,hM,hf'⟩
    · exact Or.inl (smul_zero c)
    refine Or.inr ⟨hd,‖c‖ * M,mul_nonneg (norm_nonneg _) hM,fun y => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf' y) (norm_nonneg _)

theorem degreeLevel_mono (p : X) (V : Submodule ℂ (X → ℂ)) :
    Monotone (degreeLevel p V) := by
  intro d e hde f hf
  exact ⟨hf.1,hf.2.imp_right fun h => exponent_mono h hde⟩

/-- The union of strictly lower levels. -/
def lowerDegreeLevel (p : X) (V : Submodule ℂ (X → ℂ)) (d : ℝ) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | ∃ e < d, f ∈ degreeLevel p V e}
  zero_mem' := ⟨d-1,sub_lt_self _ one_pos,Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨a,ha,hf⟩ ⟨b,hb,hg⟩
    exact ⟨max a b,max_lt ha hb,(degreeLevel p V _).add_mem
      (degreeLevel_mono p V (le_max_left _ _) hf)
      (degreeLevel_mono p V (le_max_right _ _) hg)⟩
  smul_mem' := by
    rintro c f ⟨a,ha,hf⟩
    exact ⟨a,ha,(degreeLevel p V _).smul_mem c hf⟩

variable [ProperSpace X] {p : X} {A : Subalgebra ℂ (X → ℂ)}
    (ht : ThreeCircle p A) (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V]
    (hc : ∀ f ∈ V, Continuous f) (hf : ∀ f ∈ V, f ∈ A)
    (hg : ∀ f ∈ V, (exponents p f).Nonempty)

include ht hc hf hg

/-- Realized degrees inject into the integers from one to the dimension
of the original space, by taking the rank of the corresponding level. -/
theorem finite_growthDegrees :
    (growthDegrees p V).Finite ∧ (growthDegrees p V).ncard ≤ finrank ℂ V := by
  let rank := fun d => finrank ℂ (degreeLevel p V d)
  have hle (d : ℝ) : degreeLevel p V d ≤ V := fun _ h => h.1
  have hjump (d : ℝ) (hd : d ∈ growthDegrees p V) :
      ∃ f ∈ degreeLevel p V d, f ≠ 0 ∧ sInf (exponents p f) = d := by
    obtain ⟨f,hfV,hn,rfl⟩ := hd
    exact ⟨f,⟨hfV,Or.inr (degree_mem_exponents ht (hf f hfV) (hc f hfV) hn (hg f hfV))⟩,hn,rfl⟩
  have hmap : MapsTo rank (growthDegrees p V) (Ioc 0 (finrank ℂ V)) := by
    intro d hd
    obtain ⟨f,hf',hn,_⟩ := hjump d hd
    let _ := Submodule.finiteDimensional_of_le (hle d)
    have hpos : ⊥ < degreeLevel p V d := bot_lt_iff_ne_bot.mpr
      ((Submodule.ne_bot_iff _).mpr ⟨f,hf',hn⟩)
    refine ⟨?_,Submodule.finrank_mono (hle d)⟩
    simpa only [finrank_bot] using Submodule.finrank_lt_finrank_of_lt hpos
  have hstrict : StrictMonoOn rank (growthDegrees p V) := by
    intro d _ e he hde
    let _ := Submodule.finiteDimensional_of_le (hle e)
    apply Submodule.finrank_lt_finrank_of_lt
    obtain ⟨f,hfe,hn,heq⟩ := hjump e he
    refine lt_of_le_not_ge (degreeLevel_mono p V hde.le) fun h => ?_
    have hed := csInf_le (show BddBelow (exponents p f) from ⟨0,fun t h => h.1⟩)
      ((h hfe).2.resolve_left hn)
    exact hde.not_ge (heq ▸ hed)
  have hfin := finite_Ioc (0:ℕ) (finrank ℂ V)
  exact ⟨Finite.of_injOn hmap hstrict.injOn hfin,
    by simpa using ncard_le_ncard_of_injOn rank hmap hstrict.injOn hfin⟩

/-- A complementary subspace of exact growth degree, with a single
radius threshold working for all its nonzero elements. -/
theorem exists_degree_layer {d : ℝ} (hd : d ∈ growthDegrees p V) :
    ∃ W : Submodule ℂ (X → ℂ), W ≠ ⊥ ∧ W ≤ V ∧ Disjoint (lowerDegreeLevel p V d) W ∧
      lowerDegreeLevel p V d ⊔ W = degreeLevel p V d ∧
      (∀ f ∈ W, f ≠ 0 → sInf (exponents p f) = d) ∧
      ∀ a : ℝ, 1 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop,
        ∀ f ∈ W, f ≠ 0 → a ^ (d-ε) < maxModulus p f (a*r) / maxModulus p f r := by
  have hle : lowerDegreeLevel p V d ≤ degreeLevel p V d := by
    rintro _ ⟨e,he,he'⟩
    exact degreeLevel_mono p V he.le he'
  obtain ⟨W,hdis,hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq hle
  have hw : W ≤ degreeLevel p V d := le_sup_right.trans_eq hs
  have hw' : W ≤ V := fun _ h => (hw h).1
  have hne : W ≠ ⊥ := by
    intro hz
    rw [hz,sup_bot_eq] at hs
    obtain ⟨f,hfV,hn,heq⟩ := hd
    have hm : f ∈ degreeLevel p V d :=
      ⟨hfV,Or.inr (heq ▸ degree_mem_exponents ht (hf f hfV) (hc f hfV) hn (hg f hfV))⟩
    rw [← hs] at hm
    obtain ⟨e,he,he'⟩ := hm
    have hed := csInf_le (show BddBelow (exponents p f) from ⟨0,fun t h => h.1⟩)
      (he'.2.resolve_left hn)
    exact he.not_ge (heq ▸ hed)
  have hdeg (f : X → ℂ) (hm : f ∈ W) (hn : f ≠ 0) : sInf (exponents p f) = d := by
    apply le_antisymm (csInf_le ⟨0,fun t h => h.1⟩ ((hw hm).2.resolve_left hn))
    apply le_csInf (hg _ (hw' hm))
    intro e he
    exact le_of_not_gt fun hlt => hn (Submodule.disjoint_def.mp hdis f
      ⟨e,hlt,hw' hm,Or.inr he⟩ hm)
  let _ := Submodule.finiteDimensional_of_le hw'
  exact ⟨W,hne,hw',hdis,hs,hdeg,fun _ ha _ hε => growth_ratio_subspace_lower ht W
    (fun _ h => hc _ (hw' h)) (fun _ h => hf _ (hw' h)) (fun _ h => hg _ (hw' h)) hdeg ha hε⟩

end KahlerRigidity.Liu

