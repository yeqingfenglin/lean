import CheegerColding.FiberLine

/-!
# All lines through the origin of a maximal flat are tangent to the flat
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {k : ℕ} {o : Y} {γ : ℝ → Y}

theorem maximal_flat_of_bound (hk : ¬ HasFlat (k+1) o) :
    ∃ j : ℕ, j ≤ k ∧ HasFlat j o ∧ ¬HasFlat (j+1) o := by
  induction k with
  | zero => exact ⟨0,le_rfl,hasFlat_zero o,hk⟩
  | succ k ih =>
    by_cases hq : HasFlat (k+1) o
    · exact ⟨_,le_rfl,hq,hk⟩
    obtain ⟨j,hj,hj₀,hj₁⟩ := ih hq
    exact ⟨j,Nat.le_succ_of_le hj,hj₀,hj₁⟩

theorem SplitsLines.line_in_maximal_flat [ProperSpace Y] (h : SplitsLines Y)
    {f : EuclideanSpace ℝ (Fin k) → Y} (hf : Isometry f)
    (hn : ¬HasFlat (k+1) (f 0)) (hγ : Isometry γ) (h₀ : γ 0 = f 0) :
    γ 1 ∈ range f := by
  obtain ⟨π,e,z,he⟩ := h.flat_product hf
  by_cases hz : (e (γ 1)).snd = z
  · refine ⟨(e (γ 1)).fst,e.injective ?_⟩
    rw [he]
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl hz.symm
  let D := dist (e (γ 1)).snd z
  have hD : 0 < D := dist_pos.mpr hz
  let u := fun s : ℝ => (e (γ (s/D))).snd
  have hu : Isometry u := by
    apply Isometry.of_dist_eq
    intro s t
    unfold u
    rw [h.fiber_speed hf e z he hγ h₀,Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos hD]
    exact div_mul_cancel₀ _ hD.ne'
  apply (hn (hasFlat_of_fiber e hu ?_)).elim
  simp [u,h₀,he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → Y}

theorem SplitsLines.direction_on_flat (h : SplitsLines Y) (hf : Isometry f)
    (hγ : Isometry γ) (h₀ : γ 0 = f 0) (h₁ : γ 1 ∈ range f) :
    ∃ d : E, ‖d‖ = 1 ∧ ∀ x, busemann γ (f x) = inner ℝ d x := by
  obtain ⟨d,hd⟩ := h₁
  have hn : ‖d‖ = 1 := by
    rw [← dist_zero_right d,← hf.dist_eq,hd,← h₀,hγ.dist_eq]
    norm_num
  refine ⟨d,hn,fun x => ?_⟩
  have he := h.line_formula hγ (f x) 1
  rw [← hd,h₀,hf.dist_eq,hf.dist_eq,dist_zero_right,dist_eq_norm,norm_sub_sq_real,
    hn,real_inner_comm d x] at he
  linarith only [he]

end CheegerColding
