import KahlerRigidity.Liouville
import KahlerRigidity.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The exact dimensions on flat space and with a compact factor -/

noncomputable section
namespace KahlerRigidity
open MvPolynomial
open scoped Manifold NNReal

variable {σ : Type*} [Fintype σ] {d n : ℕ}

/-- The converse estimate for a finite sum of monomials. -/
theorem growth_of_polynomial {P : MvPolynomial σ ℂ} (hp : P.totalDegree ≤ d) :
    HasGrowth 0 d (fun z => eval z P) := by
  have h := (growth (0 : σ → ℂ) d).sum_mem (t := P.support)
    (f := fun a z => eval z (monomial a (coeff a P)))
  have hm (a : σ →₀ ℕ) (ha : a ∈ P.support) :
      (fun z => eval z (monomial a (coeff a P))) ∈ growth (0 : σ → ℂ) d := by
    refine ⟨‖coeff a P‖, norm_nonneg _, fun z => ?_⟩
    dsimp only
    rw [dist_zero_left, eval_monomial, norm_mul, Finsupp.prod, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hw : weight a ≤ d := (le_totalDegree ha).trans hp
    refine le_trans ?_ (pow_le_pow_right₀ (by simp : 1 ≤ 1 + ‖z‖) hw)
    rw [weight, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans (by simp)) _
  have he : (fun z => eval z P) = ∑ a ∈ P.support, (fun z => eval z (monomial a (coeff a P))) := by
    funext z
    rw [Finset.sum_apply, ← map_sum, ← P.as_sum]
  rw [he]
  exact h hm

/-- Polynomial growth is invariant under a Lipschitz change of coordinates. -/
theorem HasGrowth.comp_lipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : Y → ℂ} {g : X → Y} {K : ℝ≥0} {x : X} {y : Y}
    (h : HasGrowth y d f) (hl : LipschitzWith K g) (hc : g x = y) :
    HasGrowth x d (f ∘ g) := by
  obtain ⟨M,hM,hb⟩ := h
  subst y
  refine ⟨M * (1 + (K : ℝ)) ^ d, by positivity, fun z => (hb _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hM
  apply pow_le_pow_left₀ (by positivity)
  linarith [hl.dist_le_mul x z, dist_nonneg (x := x) (y := z), K.coe_nonneg]

/-- Polynomial model in global bi-Lipschitz coordinates on which the algebra
is precisely the pullback of the differentiable functions. -/
def polynomialEquiv {Y : Type*} [MetricSpace Y] (A : Subalgebra ℂ (Y → ℂ))
    (e : (σ → ℂ) ≃ Y) {K L : ℝ≥0} (he : LipschitzWith K e) (hi : LipschitzWith L e.symm)
    (hA : ∀ f, f ∈ A ↔ Differentiable ℂ (f ∘ e)) (d : ℕ) :
    restrictTotalDegree σ ℂ d ≃ₗ[ℂ] growthSpace A (e 0) d := by
  let F : restrictTotalDegree σ ℂ d →ₗ[ℂ] growthSpace A (e 0) d :=
    { toFun := fun P => ⟨fun y => eval (e.symm y) P.val, mem_growthSpace.mpr ⟨by
        rw [hA]
        simp only [Function.comp_def, Equiv.symm_apply_apply]
        exact (AnalyticOnNhd.eval_mvPolynomial P.val).contDiff (n := 1) |>.differentiable one_ne_zero,
        (growth_of_polynomial ((mem_restrictTotalDegree ..).mp P.property)).comp_lipschitz
          hi (e.symm_apply_apply 0)⟩⟩
      map_add' := fun P Q => Subtype.ext (funext fun y => map_add (eval (e.symm y)) P.val Q.val)
      map_smul' := fun c P => Subtype.ext (funext fun y => smul_eval (e.symm y) P.val c) }
  apply LinearEquiv.ofBijective F
  constructor
  · intro P Q h
    apply Subtype.ext
    apply MvPolynomial.funext
    intro z
    have hp : eval (e.symm (e z)) P.val = eval (e.symm (e z)) Q.val :=
      congrFun (congrArg Subtype.val h) (e z)
    simpa using hp
  · intro f
    have hg := ((mem_growthSpace.mp f.property).2).comp_lipschitz he (x := 0) rfl
    obtain ⟨P,hP,heval⟩ :=
      polynomial_of_differentiable_growth ((hA _).mp f.property.1) hg
    refine ⟨⟨P,(mem_restrictTotalDegree ..).mpr hP⟩, Subtype.ext ?_⟩
    funext y
    have h := heval (e.symm y)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at h
    exact h

/-- The comparison value N₁ for the Euclidean metric and the full
MDifferentiable algebra. -/
theorem euclidean_dimension (n d : ℕ) :
    Module.finrank ℂ (growthSpace (holAlgebra 𝓘(ℂ, EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n))) 0 d) = N₁ n d := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let A := holAlgebra 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))
  have ha (f) : f ∈ A ↔ Differentiable ℂ (f ∘ e.toEquiv) := by
    change MDifferentiable _ _ f ↔ _
    rw [mdifferentiable_iff_differentiable]
    constructor
    · exact fun hf => hf.comp e.differentiable
    · intro hf
      change Differentiable ℂ (f ∘ e) at hf
      simpa only [Function.comp_assoc, ContinuousLinearEquiv.self_comp_symm,
        Function.comp_id] using! hf.comp e.symm.differentiable
  have h := (polynomialEquiv A e.toEquiv e.lipschitz e.symm.lipschitz ha d).finrank_eq
  rw [finrank_degree_le, Fintype.card_fin] at h
  rw [show e.toEquiv 0 = 0 from map_zero e] at h
  exact h.symm

/-- The compact-factor example in §1.2 attains N₃. -/
theorem compact_factor_dimension {K Y : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [MetricSpace Y] [ChartedSpace K Y] [CompactSpace Y] [PreconnectedSpace Y]
    [IsManifold 𝓘(ℂ, K) 1 Y] (m d : ℕ) (q : Y) :
    Module.finrank ℂ (growthSpace
      (holAlgebra (𝓘(ℂ, EuclideanSpace ℂ (Fin m)).prod 𝓘(ℂ, K))
        (EuclideanSpace ℂ (Fin m) × Y)) (0,q) d) = N₃ (m+1) d := by
  rw [← (compactFactorEquiv (0 : EuclideanSpace ℂ (Fin m)) q d).finrank_eq,
    euclidean_dimension]
  rfl

end KahlerRigidity
