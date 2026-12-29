import CheegerColding.AffineCritical
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local transversality by affine perturbations

The exceptional parameters lie in a finite union of images of dimension
at most one less than the dimension of the parameter space. No global
Sard theorem is required.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.Parity

open Module
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

variable {v : V} {φ₀ : V →L[ℝ] ℝ} {f : E → V} {U : Set E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem critical_smooth (t : CriticalParams E v φ₀) (hf : ContDiffAt ℝ ∞ f t.1) :
    ContDiffAt ℝ 1 (criticalParam f v φ₀) t := by
  have hd : ContDiffAt ℝ 1 (fun t : CriticalParams E v φ₀ => fderiv ℝ f t.1) t :=
    (hf.fderiv_right (m := 1) (by decide)).comp t contDiffAt_fst
  have hc : ContDiffAt ℝ 1 (fun t : CriticalParams E v φ₀ =>
      (hyperplane φ₀).subtypeL.comp t.2.2) t := by fun_prop
  have hp : ContDiffAt ℝ 1 (fun t : CriticalParams E v φ₀ => φ₀ + t.2.1.val) t := by
    change ContDiffAt ℝ 1 (fun t : CriticalParams E v φ₀ =>
      φ₀ + (evalKer v).subtypeL t.2.1) t
    fun_prop
  have hA := hc.sub ((hp.clm_comp (hd.add hc)).smulRight (contDiffAt_const (c := v)))
  exact hA.prodMk (((hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).comp t contDiffAt_fst).add
    (hA.clm_apply contDiffAt_fst)).neg

set_option maxHeartbeats 600000 in
theorem dim_critical (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (h₀ : φ₀ v = 1) :
    dimH (critical f U v) ≤ ↑(finrank ℝ (AffineParams E V) - 1) := by
  let T := {t : CriticalParams E v φ₀ | t.1 ∈ U}
  rw [← critical_rank E h₀, Nat.add_sub_cancel]
  refine (dimH_mono (critical_subset h₀)).trans ?_
  calc
    dimH (criticalParam f v φ₀ '' T) ≤ dimH T := by
      apply dimH_image_le_of_locally_lipschitzOn
      intro t ht
      obtain ⟨C,s,hs,hl⟩ := (critical_smooth t (hf t.1 ht)).exists_lipschitzOnWith
      exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,hl⟩
    _ ≤ _ := (dimH_mono (subset_univ T)).trans_eq (Real.dimH_univ_eq_finrank (CriticalParams E v φ₀))

omit [FiniteDimensional ℝ E] in
theorem annihilator (D : E →L[ℝ] V) (h : ¬ Function.Surjective D) :
    ∃ i, ∃ φ : V →L[ℝ] ℝ, φ (finBasis ℝ V i) = 1 ∧ ∀ y, φ (D y) = 0 := by
  let b := finBasis ℝ V
  let R := LinearMap.range D.toLinearMap
  obtain ⟨i,hi⟩ : ∃ i, b i ∉ R := by
    by_contra! h'
    apply h
    apply (LinearMap.range_eq_top (f := D.toLinearMap)).mp
    apply top_unique
    rw [← b.span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h' i)
  obtain ⟨ψ,hψ,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  refine ⟨i,(ψ (b i))⁻¹ • ψ.toContinuousLinearMap,?_,?_⟩
  · exact inv_mul_cancel₀ hψ
  · intro y
    have hz : ψ (D y) ∈ R.map ψ := ⟨D y, ⟨y,rfl⟩, rfl⟩
    rw [he,Submodule.mem_bot] at hz
    change (ψ (b i))⁻¹ * ψ (D y) = 0
    rw [hz,mul_zero]

theorem dense_regular_affine (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    Dense {q : AffineParams E V | ∀ x ∈ U, f x + q.1 x + q.2 = 0 →
      Function.Surjective (fderiv ℝ f x + q.1)} := by
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    apply dense_univ.mono
    exact fun q _ x _ _ y => ⟨0, Subsingleton.elim _ _⟩
  | inr hs =>
    let b := finBasis ℝ V
    have hh : dimH (⋃ i, critical f U (b i)) < finrank ℝ (AffineParams E V) := by
      rw [dimH_iUnion,iSup_lt_iff]
      refine ⟨↑(finrank ℝ (AffineParams E V) - 1),Nat.cast_lt.mpr
        (Nat.sub_lt (finrank_pos (R := ℝ)) Nat.one_pos),fun i => ?_⟩
      apply dim_critical hf (φ₀ := (b.coord i).toContinuousLinearMap)
      change b.coord i (b i) = 1
      simp
    apply (dense_compl_of_dimH_lt_finrank hh).mono
    intro q hq x hx he
    by_contra h
    obtain ⟨i,φ,hφ,hD⟩ := annihilator _ h
    exact hq (mem_iUnion.mpr ⟨i,x,hx,he,φ,hφ,hD⟩)

end CheegerColding.Parity