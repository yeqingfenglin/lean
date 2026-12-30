import KahlerRigidity.GrowthGap

/-!
# Approximation on expanding balls by one fixed growth space

The projection uses finitely many evaluations at the original scale.
It works simultaneously at all radii at least one. A bound at a
sufficiently distant outer scale controls the error on the inner ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Metric Filter Real
open scoped Topology Manifold

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X] [ProperSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ}

def ApproximatingProjection (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ)
    (P : (X → ℂ) →ₗ[ℂ] (X → ℂ)) : Prop :=
  Continuous P ∧ (∀ f, P f ∈ growthSpace A p d) ∧
    (∀ f ∈ growthSpace A p d, P f = f) ∧
    ∀ B ε : ℝ, 0 < B → 0 < ε → ∃ T : ℝ, 1 < T ∧
      ∀ R : ℝ, 1 ≤ R → ∀ f ∈ A,
        (∀ x, dist p x ≤ R → ‖f x‖ ≤ B) →
        (∀ x, dist p x ≤ R*T → ‖f x‖ ≤ B * T^d) →
        ∀ x, dist p x ≤ R → ‖f x - P f x‖ ≤ ε

theorem polynomial_approximation (hg : UniformGradient A)
    (ht : ∀ x, ThreeCircle x A) (hc : ∀ f ∈ A, Continuous f)
    (hl : ∀ {F : ℕ → X → ℂ} {g : X → ℂ}, (∀ i, F i ∈ A) →
      TendstoLocallyUniformlyOn F g atTop univ → g ∈ A) (p : X) (d : ℕ) :
    ∃ P, ApproximatingProjection A p d P := by
  obtain ⟨P,hP,hmem,he⟩ := projection hg ht hc p d
  refine ⟨P,hP,hmem,he,fun B ε hB hε => ?_⟩
  let C := 1 + 2*B/ε
  obtain ⟨T,hT,hgap⟩ := growth_gap hg (ht p) hc hl hP he C
  refine ⟨T,hT,fun R hR f hf hi ho x hx => ?_⟩
  let g := f - P f
  have hG : g ∈ A := A.sub_mem hf (hmem f).1
  have hz : P g = 0 := by rw [show g = f - P f by rfl,map_sub,he _ (hmem f),sub_self]
  have hg' := hc _ hG
  have hR₀ := zero_lt_one.trans_le hR
  have hT₀ := zero_lt_one.trans hT
  let M := maxModulus p g R
  have hM : 0 ≤ M := modulus_nonneg p hg' hR₀
  have hM' := (maxModulus_spec p hg' hR₀).2
  have hsub (z) (hz : dist p z ≤ R) : ‖P f z‖ ≤ B + M := by
    have hl : P f z = f z - g z := (sub_sub_cancel (f z) (P f z)).symm
    rw [hl]
    exact (norm_sub_le _ _).trans (add_le_add (hi _ hz) (hM' _ hz))
  obtain ⟨y,hy,hy'⟩ := (maxModulus_spec p hg' (mul_pos hR₀ hT₀)).1
  have hle : C*T^d*M ≤ B*T^d + (B+M)*T^d := by
    apply le_trans (hgap R hR g hG hz)
    rw [hy']
    exact (norm_sub_le _ _).trans (add_le_add (ho y hy)
      ((ht p).rescale (hmem f) hR₀ (add_pos_of_pos_of_nonneg hB hM) hsub hT.le hy))
  have h₁ : C*M ≤ B+B+M := by
    apply le_of_mul_le_mul_right _ (pow_pos hT₀ d)
    linarith only [hle]
  apply (hM' x hx).trans
  have h₂ : 2*B/ε * M ≤ 2*B := by unfold C at h₁; linarith only [h₁]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*B/ε)
  exact h₂.trans_eq (div_mul_cancel₀ _ hε.ne').symm

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem holomorphic_approximation
    (hg : UniformGradient (holomorphicAlgebra n (X := X)))
    (ht : ∀ x : X, ThreeCircle x (holomorphicAlgebra n)) (p : X) (d : ℕ) :
    ∃ P, ApproximatingProjection (holomorphicAlgebra n) p d P :=
  polynomial_approximation hg ht (fun _ hf => MDifferentiable.continuous hf)
    (fun hF h => KahlerRigidity.AtlasInverse.holomorphic_of_limit hF h) p d

end KahlerRigidity.Liu.GrowthApproximation
