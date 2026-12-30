import KahlerRigidity.UniformDerivationProper
import KahlerRigidity.HighGrowth

/-!
# Spectral decomposition on the growth filtration

Every integral growth space has finite dimension. This permits a single
diagonal action on their union without assuming finite generation of the
algebra of polynomial-growth functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Module

namespace KahlerRigidity.UniformDerivation

open scoped Manifold Topology
open CheegerColding

variable {X : Type*} [MetricSpace X] {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
  {p : X} {L T : Module.End ℂ (X → ℂ)}


/-- Holomorphic functions of some polynomial growth. -/
def polys (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (p : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | ∃ k, f ∈ O n p k}
  mul_mem' := by
    rintro f h ⟨a,hf⟩ ⟨b,hh⟩
    exact ⟨a+b,growth_product hf hh⟩
  add_mem' := by
    rintro f h ⟨a,hf⟩ ⟨b,hh⟩
    exact ⟨max a b,(O _ _ _).add_mem (growth_mono (le_max_left _ _) hf)
      (growth_mono (le_max_right _ _) hh)⟩
  algebraMap_mem' c := ⟨0,mem_growthSpace.mpr ⟨(holomorphicAlgebra n).algebraMap_mem c,
    ‖c‖,norm_nonneg _,fun _ => by simp⟩⟩

theorem hol {f : X → ℂ} (hf : f ∈ polys n p) :
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f := by
  obtain ⟨k,hk⟩ := hf
  exact hk.1

/-- The two properties of the derivation used for algebraic extension. -/
structure Preserving (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (p : X)
    (T : Module.End ℂ (X → ℂ)) : Prop where
  maps : ∀ k, ∀ f ∈ O n p k, T f ∈ O n p k
  mul : ∀ f ∈ polys n p, ∀ h ∈ polys n p, T (f*h) = T f * h + f * T h

theorem Preserving.polynomial (hT : Preserving n p T) :
    ∀ f ∈ polys n p, T f ∈ polys n p := by
  rintro f ⟨k,hf⟩
  exact ⟨k,hT.maps k f hf⟩

theorem Preserving.constant (hT : Preserving n p T) (c : ℂ) : T (fun _ => c) = 0 := by
  have hm := hT.mul 1 (polys _ _).one_mem 1 (polys _ _).one_mem
  simp only [one_mul,mul_one] at hm
  have h1 : T 1 = 0 := add_left_cancel (hm.symm.trans (add_zero _).symm)
  rw [show (fun _ : X => c) = c • (1 : X → ℂ) from funext fun _ => (mul_one c).symm]
  rw [map_smul,h1,smul_zero]

theorem spectral_family {e : ℕ} (hL : Preserving n p L)
    (hfin : ∀ k, FiniteDimensional ℂ (O n p k))
    (hpos : ∀ (μ : ℂ) (f : X → ℂ), f ∈ O n p e → (∃ a b, f a ≠ f b) →
      (∃ c : ℂ, ∀ x, L f x = μ * f x + c) → 0 < μ.re)
    (hproper : ∃ (k : ℕ) (F : X → Fin k → ℂ),
      (∀ j, (fun x => F x j) ∈ O n p e) ∧ IsProperMap F) :
    ∃ (T : Module.End ℂ (X → ℂ)) (E : Set (X → ℂ)) (w : (X → ℂ) → ℝ),
      Preserving n p T ∧ (∀ f ∈ E, f ∈ polys n p) ∧
      (∀ f ∈ E, T f = (w f : ℂ) • f) ∧
      (∀ k, ∀ f ∈ O n p k, (fun x => f x - f p) ∈
        Submodule.span ℂ {fun x => g x - g p | g ∈ E}) ∧
      ∃ (r : ℕ) (F : Fin r → X → ℂ), (∀ i, F i ∈ E) ∧
        (∀ i, 0 < w (F i)) ∧ IsProperMap (fun x i => F i x) := by
  classical
  obtain ⟨T,hT⟩ := exists_real_part L
  let E : Set (X → ℂ) := {f | f ∈ polys n p ∧ ∃ μ, f ∈ L.maxGenEigenspace μ}
  have hspan (k) : O n p k ≤ Submodule.span ℂ E := by
    let _ := hfin k
    exact (le_span_of_invariant L (hL.maps k)).trans (Submodule.span_mono (by
      rintro f ⟨hf,hμ⟩
      exact ⟨⟨k,hf⟩,hμ⟩))
  have hreal (f : X → ℂ) : ∃ t : ℝ, f ∈ E → T f = (t : ℂ) • f := by
    by_cases h : f ∈ E
    · obtain ⟨μ,hμ⟩ := h.2
      exact ⟨μ.re,fun _ => hT μ f hμ⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose w hw using hreal
  refine ⟨T,E,w,⟨?_,?_⟩,fun _ hf => hf.1,hw,fun k f hf =>
    span_centered (hspan k hf) p,?_⟩
  · intro k
    let _ := hfin k
    exact real_part_maps hT (hL.maps k)
  · apply real_part_mul hT hL.polynomial hL.mul
    rintro f ⟨k,hk⟩
    exact hspan k hk
  · obtain ⟨k,F,hF,hP⟩ := hproper
    let A := {f | f ∈ E ∧ 0 < w f}
    have hc : ∀ f ∈ A, Continuous f := fun _ hf => (hol hf.1.1).continuous
    have hle : O n p e ≤ Submodule.span ℂ (insert 1 A) := by
      let _ := hfin e
      apply (le_span_of_invariant L (hL.maps e)).trans
      apply Submodule.span_le.mpr
      rintro f ⟨hf,μ,hμ⟩
      by_cases hconst : ∀ y, f y = f p
      · have he : f = f p • (1 : X → ℂ) := funext fun y => (hconst y).trans (mul_one _).symm
        rw [he]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _))
      have hμpos : 0 < μ.re := by
        by_contra hn
        exact hconst (constant_of_nonpos (hL.maps e) hpos hf hμ hn p)
      have hE : f ∈ E := ⟨⟨e,hf⟩,μ,hμ⟩
      have hf0 : f ≠ 0 := by
        intro hz
        exact hconst (by rw [hz]; exact fun _ => rfl)
      have hwμ := smul_left_injective ℂ hf0 ((hw f hE).symm.trans (hT μ f hμ))
      rw [Complex.ofReal_inj] at hwμ
      exact Submodule.subset_span (mem_insert_of_mem _ (show f ∈ A from
        ⟨hE,hwμ.symm ▸ hμpos⟩))
    obtain ⟨r,G,hG,hg⟩ := proper_subfamily hc hP (fun j => hle (hF j))
    exact ⟨r,G,fun i => (hG i).1,fun i => (hG i).2,hg⟩


end KahlerRigidity.UniformDerivation
