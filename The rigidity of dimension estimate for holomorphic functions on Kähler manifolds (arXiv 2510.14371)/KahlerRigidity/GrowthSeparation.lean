import KahlerRigidity.GrowthApproximation

/-!
# Separation at infinity in a fixed growth space

A function separating a distant point from the basepoint need only
satisfy bounds on two finite balls. The order of the outer bound is
fixed before choosing the ratio of radii.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}


def ScaleSeparation (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) : Prop :=
  ∃ B a : ℝ, 0 < B ∧ 0 < a ∧
    ∀ T : ℝ, 1 < T → ∃ R₀ : ℝ, ∀ x : X, R₀ ≤ dist p x →
      ∃ f ∈ A, a ≤ ‖f x - f p‖ ∧
        (∀ y, dist p y ≤ dist p x → ‖f y‖ ≤ B) ∧
        (∀ y, dist p y ≤ dist p x * T → ‖f y‖ ≤ B * T^d)

def GrowthSeparation (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) : Prop :=
  ∃ B a R₀ : ℝ, 0 < B ∧ 0 < a ∧ ∀ x : X, R₀ ≤ dist p x →
    ∃ f ∈ growthSpace A p d, f p = 0 ∧ a ≤ ‖f x‖ ∧
      ∀ y, dist p y ≤ dist p x → ‖f y‖ ≤ B

omit [ProperSpace X] in
theorem const_mem_growthSpace (c : ℂ) : (fun _ => c) ∈ growthSpace A p d := by
  refine mem_growthSpace.mpr ⟨A.algebraMap_mem c, ‖c‖, norm_nonneg _, fun y => ?_⟩
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp [dist_nonneg]))

omit [ProperSpace X] in
theorem ScaleSeparation.project (h : ScaleSeparation A p d)
    {P : (X → ℂ) →ₗ[ℂ] (X → ℂ)} (hP : ApproximatingProjection A p d P) :
    GrowthSeparation A p d := by
  obtain ⟨B,a,hB,ha,sep⟩ := h
  obtain ⟨T,hT,happ⟩ := hP.2.2.2 B (a/4) hB (by positivity)
  obtain ⟨R,hsep⟩ := sep T hT
  refine ⟨2*B + a/2,a/2,max 1 R,by positivity,by positivity,fun x hx => ?_⟩
  obtain ⟨f,hf,hfx,h₁,h₂⟩ := hsep x (le_of_max_le_right hx)
  have he := happ _ (le_of_max_le_left hx) f hf h₁ h₂
  have hp := he p (by simp [dist_nonneg])
  refine ⟨P f - fun _ => P f p, (growthSpace A p d).sub_mem (hP.2.1 f)
    (const_mem_growthSpace _), sub_self _, ?_, fun y hy => ?_⟩
  · change a/2 ≤ ‖P f x - P f p‖
    have h₃ := norm_sub_le (f x - P f x) (f p - P f p)
    have h₄ := norm_add_le (f x - P f x - (f p - P f p)) (P f x - P f p)
    rw [show f x - P f x - (f p - P f p) + (P f x - P f p) = f x - f p by abel] at h₄
    linarith [he x le_rfl]
  · change ‖P f y - P f p‖ ≤ _
    have hub : ∀ z, dist p z ≤ dist p x → ‖P f z‖ ≤ B + a/4 := by
      intro z hz
      have ht := norm_sub_le (f z) (f z - P f z)
      rw [sub_sub_cancel] at ht
      exact ht.trans (add_le_add (h₁ z hz) (he z hz))
    linarith [norm_sub_le (P f y) (P f p), hub y hy, hub p (by simp [dist_nonneg])]

end KahlerRigidity.Liu.GrowthApproximation
