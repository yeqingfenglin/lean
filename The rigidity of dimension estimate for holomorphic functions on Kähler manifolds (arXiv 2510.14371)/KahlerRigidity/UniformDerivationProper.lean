import KahlerRigidity.UniformDerivationBasic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# A proper family in the positive spectral subspace
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Module

namespace KahlerRigidity.UniformDerivation


variable {X : Type*} {L : Module.End ℂ (X → ℂ)}

/-- The quotient condition rules out every nonconstant vector in a
generalized eigenspace of nonpositive real part. -/
theorem constant_of_nonpos {P : Submodule ℂ (X → ℂ)}
    (hinv : ∀ f ∈ P, L f ∈ P)
    (hpos : ∀ (μ : ℂ) (f : X → ℂ), f ∈ P → (∃ a b, f a ≠ f b) →
      (∃ c : ℂ, ∀ x, L f x = μ * f x + c) → 0 < μ.re)
    {f : X → ℂ} {μ : ℂ} (hf : f ∈ P) (hμ : f ∈ L.maxGenEigenspace μ) (hne : ¬0 < μ.re)
    (p : X) : ∀ y, f y = f p := by
  obtain ⟨k,hk⟩ := (L.mem_maxGenEigenspace _ _).mp hμ
  clear hμ
  induction k generalizing f with
  | zero =>
    simp only [pow_zero,Module.End.one_apply] at hk
    simp [hk]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    have he := ih (P.sub_mem (hinv f hf) (P.smul_mem μ hf)) hk
    intro y
    by_contra h
    apply hne (hpos μ f hf ⟨y,p,h⟩ ⟨(L f - μ • f) p,fun z => ?_⟩)
    rw [← he z]
    change L f z = μ * f z + (L f z - μ * f z)
    ring

/-- Subtracting the value at a basepoint respects linear generation. -/
theorem span_centered {E : Set (X → ℂ)} {f : X → ℂ}
    (hf : f ∈ Submodule.span ℂ E) (p : X) :
    (fun x => f x - f p) ∈ Submodule.span ℂ {fun x => g x - g p | g ∈ E} := by
  let S := Submodule.span ℂ {fun x => g x - g p | g ∈ E}
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
  | zero => simp only [Pi.zero_apply,sub_self]; exact S.zero_mem
  | add x y _ _ hx hy =>
    convert S.add_mem hx hy using 1
    funext z
    simp only [Pi.add_apply]
    abel
  | smul a x _ hx =>
    convert S.smul_mem a hx using 1
    funext z
    simp only [Pi.smul_apply, smul_sub]

variable [TopologicalSpace X]

/-- A proper tuple of affine combinations factors continuously through
a proper tuple of the generators. -/
theorem proper_subfamily {E : Set (X → ℂ)} (hc : ∀ f ∈ E, Continuous f)
    {k : ℕ} {F : X → Fin k → ℂ} (hF : IsProperMap F)
    (hs : ∀ j, (fun x => F x j) ∈ Submodule.span ℂ (insert 1 E)) :
    ∃ (r : ℕ) (G : Fin r → X → ℂ), (∀ i, G i ∈ E) ∧ IsProperMap (fun x i => G i x) := by
  classical
  let t := Finset.univ.image (fun i x => F x i)
  have ht : (t : Set (X → ℂ)) ⊆ Submodule.span ℂ (insert 1 E) := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact hs i
  obtain ⟨u,hu,hsu⟩ := Submodule.subset_span_finite_of_subset_span ht
  let v := u.filter (· ∈ E)
  let e := (Fintype.equivFin v).symm
  let G : Fin (Fintype.card v) → X → ℂ := fun i => e i
  have hG : ∀ i, G i ∈ E := fun i => (Finset.mem_filter.mp (e i).property).2
  let g := fun x i => G i x
  have hfac (f : X → ℂ) (hf : f ∈ Submodule.span ℂ (u : Set (X → ℂ))) :
      ∃ H : (Fin (Fintype.card v) → ℂ) → ℂ, Continuous H ∧ ∀ x, H (g x) = f x := by
    induction hf using Submodule.span_induction with
    | mem y hy =>
      rcases hu hy with he | he
      · subst y
        exact ⟨fun _ => 1,continuous_const,fun _ => rfl⟩
      · obtain ⟨i,hi⟩ := e.surjective ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩⟩
        exact ⟨fun z => z i,continuous_apply i,fun x => by
          change (e i).val x = y x
          rw [hi]⟩
    | zero => exact ⟨fun _ => 0, continuous_const,fun _ => rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨A,hA,ha⟩ := ha
      obtain ⟨B,hB,hb⟩ := hb
      exact ⟨A+B,hA.add hB,fun x => by simp only [Pi.add_apply,ha,hb]⟩
    | smul a f _ hf =>
      obtain ⟨H,hH,hf⟩ := hf
      exact ⟨a • H,continuous_const.smul hH,fun x => by simp only [Pi.smul_apply,hf]⟩
  choose H hH he using fun i => hfac (fun x => F x i)
    (hsu (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  refine ⟨_,G,hG,isProperMap_of_comp_of_t2 (continuous_pi (fun i => hc _ (hG i)))
    (continuous_pi hH) ?_⟩
  convert hF using 1
  exact funext fun x => funext fun i => he i x



end KahlerRigidity.UniformDerivation
