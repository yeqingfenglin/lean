import PDEWeak.RoughSobolevCompact
import InteriorCMA.Analysis

/-!
# Interior Sobolev regularity from local gradient bounds

The weak derivatives are represented by the actual Fréchet derivatives.
All tests are compactly supported in the given open set. The argument
works directly in the real tangent space of the complex model.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
namespace RoughSobolev

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Local Sobolev regularity of order two with the specified representatives.
The two integration by parts identities hold in all real directions. -/
structure LocalW2p (Ω : Set E) (u : E → ℝ) (p : ℝ≥0∞) : Prop where
  regular : ContDiffOn ℝ 1 u Ω
  ae_hessian : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (fderiv ℝ u) x
  mem : ∀ K : Set E, IsCompact K → K ⊆ Ω →
    MemLp u p (volume.restrict K) ∧ MemLp (fderiv ℝ u) p (volume.restrict K) ∧
    MemLp (fderiv ℝ (fderiv ℝ u)) p (volume.restrict K)
  gradient : ∀ (a : E) (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → (∫ x in Ω, ψ x * fderiv ℝ u x a) =
      -(∫ x in Ω, fderiv ℝ ψ x a * u x)
  hessian : ∀ (a b : E) (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω → (∫ x in Ω, ψ x * fderiv ℝ (fderiv ℝ u) x a b) =
      -(∫ x in Ω, fderiv ℝ ψ x a * fderiv ℝ u x b)

/-- A single test of the distributional Hessian. -/
theorem LocalW2p.integral_hessian {Ω : Set E} {u : E → ℝ} {p : ℝ≥0∞}
    (h : LocalW2p Ω u p) (a b : E) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, ψ x * fderiv ℝ (fderiv ℝ u) x a b) =
      ∫ x in Ω, fderiv ℝ (fderiv ℝ ψ) x b a * u x := by
  let B := ContinuousLinearMap.apply ℝ ℝ a
  have hd := hψ.fderiv_right (m := ∞) (by simp)
  have he (x : E) : fderiv ℝ (fun y => fderiv ℝ ψ y a) x b =
      fderiv ℝ (fderiv ℝ ψ) x b a := by
    have hB := B.hasFDerivAt.comp x ((hd.differentiable (by simp)) x).hasFDerivAt
    change fderiv ℝ (B ∘ fderiv ℝ ψ) x b = _
    rw [hB.fderiv]
    rfl
  have hg := h.gradient b (fun y => fderiv ℝ ψ y a) (hd.clm_apply contDiff_const)
    (hc.fderiv_apply ℝ a) ((tsupport_fderiv_apply_subset ℝ a).trans ht)
  rw [h.hessian a b ψ hψ hc ht,hg,neg_neg]
  simp only [he]

end RoughSobolev

open RoughSobolev

/-- The interior Sobolev conclusion for all finite exponents and infinity.
Only the constants on compact neighborhoods of test supports enter the proof. -/
theorem rough_sobolev {n : ℕ} {Ω : Set (ComplexModel n)} {u : ComplexModel n → ℝ}
    (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ InteriorCMA.GradientBound u (ball x r) 1 C)
    (p : ℝ≥0∞) : RoughSobolev.LocalW2p Ω u p := by
  have hD : ∀ x ∈ Ω, DifferentiableAt ℝ u x := by
    intro x hx
    obtain ⟨r,C,hr,_,hb⟩ := h x hx
    exact hb.diff x (mem_ball_self hr)
  have hG : LocallyLipschitzOn Ω (fderiv ℝ u) := by
    intro x hx
    obtain ⟨r,C,hr,hC,hb⟩ := h x hx
    refine ⟨⟨C,hC⟩,ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [dist_eq_norm]
    have hyz := hb.holder z hz y hy
    rw [Real.rpow_one] at hyz
    exact hyz
  have hC (x) (hx : x ∈ Ω) : ContDiffAt ℝ 1 u x :=
    contDiffAt_one_iff.mpr ⟨fderiv ℝ u,Ω,hΩ.mem_nhds hx,hG.continuousOn,
      fun y hy => (hD y hy).hasFDerivAt⟩
  have hu : LocallyLipschitzOn Ω u := by
    intro x hx
    obtain ⟨C,t,ht,hl⟩ := (hC x hx).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩
  refine ⟨fun x hx => (hC x hx).contDiffWithinAt,ae_diff hΩ hG,?_,?_,?_⟩
  · intro K hK hi
    exact ⟨memLp_compact p hu hK hi,memLp_compact p hG hK hi,memLp_fderiv p hΩ hG hK hi⟩
  · intro a ψ hψ hc ht
    exact integral_fderiv hΩ hu (ContinuousLinearMap.id ℝ ℝ) a hψ hc ht
  · intro a b ψ hψ hc ht
    exact integral_fderiv hΩ hG (ContinuousLinearMap.apply ℝ ℝ b) a hψ hc ht

end PDEWeak
