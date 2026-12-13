import CriticalMT.DomainSharp
import CriticalMT.Translation

/-!
# The full range of admissible powers and coefficients on a fixed domain
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal Topology
open KEBall KEBall.Cegrell KEBall.BedfordTaylor KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsSmoothPshOn isSmoothPshOn_of_psh smoothDensity)
noncomputable section
namespace CriticalMT
variable {n : ℕ} {Ω W : Opens (ComplexModel n)} {R r b : ℝ} {a : ComplexModel n}

variable {ψ u : ComplexModel n → ℝ}


/-- Uniform boundedness in the smooth zero-boundary class. -/
def UniformBound (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (W : Opens (ComplexModel n)) (p A : ℝ) : Prop :=
  ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ u : ComplexModel n → ℝ, ∀ hu : TestDomain Ω u W,
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (A * |u z / paperNorm n (boundedEnergy (hu.mem hΩ))| ^ p))) ≤ B

theorem uniform_iff (hn : 0 < n) (hR : 0 < R) (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball 0 R)
    (h : TestDomain Ω ψ W) {p A : ℝ} (hp : 0 < p) (ha : 0 < A) :
    UniformBound hΩ W p A ↔
    p < ((n:ℝ)+1)/n ∨ p = ((n:ℝ)+1)/n ∧ A ≤ paperAlpha n := by
  constructor
  · rintro ⟨B,hB,hU⟩
    rcases lt_trichotomy p (((n:ℝ)+1)/n) with hl | he | hg
    · exact Or.inl hl
    · refine Or.inr ⟨he,?_⟩
      subst p
      by_contra! hA
      obtain ⟨u,hu,hlarge⟩ := domain_coefficient_sharp hn hΩ h hA B.toReal
      rw [ENNReal.ofReal_toReal hB.ne] at hlarge
      exact hlarge.not_ge (hU u hu)
    obtain ⟨u,hu,hlarge⟩ := domain_power_sharp hn hΩ h hg ha B.toReal
    rw [ENNReal.ofReal_toReal hB.ne] at hlarge
    exact (hlarge.not_ge (hU u hu)).elim
  · intro hr
    have hcomp : ∃ K : ℝ, ∀ x : ℝ, A*|x|^p ≤ K + paperAlpha n * |x| ^ (((n:ℝ)+1)/n) := by
      rcases hr with hl | ⟨he,hA⟩
      · exact ⟨_,power_exponent_le hp hl ha (show 0 < paperAlpha n by unfold paperAlpha; positivity)⟩
      exact ⟨0,fun x => by rw [zero_add,he]; exact mul_le_mul_of_nonneg_right hA (by positivity)⟩
    obtain ⟨K,hK⟩ := hcomp
    let C := volume (ball (0 : ComplexModel n) R) *
      ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n))
    have hC : C < ⊤ := ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
    refine ⟨ENNReal.ofReal (Real.exp K) * C,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC,?_⟩
    intro u hu
    refine le_trans ?_ (mul_le_mul_right (critical_domain hn hR hΩ (hu.mem hΩ) hu.nonzero) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    dsimp only
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hK _))

/-- The statement with the original enclosing ball and no absolute value. -/
theorem critical_smooth_any_center (hn : 0 < n) (hR : 0 < R)
    (hΩ : (Ω : Set (ComplexModel n)) ⊆ ball a R) (hu : TestDomain Ω u W) :
    (∫⁻ z in (Ω : Set (ComplexModel n)),
      ENNReal.ofReal (Real.exp (paperAlpha n *
        (-u z / paperNorm n (boundedEnergy (hu.mem (origin_bound a hΩ)))) ^ (((n:ℝ)+1)/n)))) ≤
      volume (ball (0 : ComplexModel n) R) *
        ENNReal.ofReal (criticalConstant n * Real.exp (harmonicConstant n)) := by
  let hv := hu.mem (origin_bound a hΩ)
  have hp := paperNorm_pos n (energy_pos_of_nonzero hn (origin_bound a hΩ) hv hu.nonzero)
    (boundedEnergy_lt_top hv)
  refine le_trans ?_ (critical_any_center a hn hR hΩ hv hu.nonzero)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
  rw [abs_div, abs_of_nonpos (nonpositive_bounded hn (origin_bound a hΩ) hv z hz), abs_of_pos hp]

end CriticalMT
