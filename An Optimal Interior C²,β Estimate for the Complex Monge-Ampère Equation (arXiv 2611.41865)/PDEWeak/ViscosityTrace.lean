import PDEWeak.TouchPSD
import PDEWeak.UpperTests
import InteriorCMA.OriginalData

/-!
# The mixed trace inequality in the viscosity sense

An upper test for a continuous Bedford–Taylor solution has nonnegative
complex Hessian. At points of lower semicontinuity of the density its
determinant dominates the density. The matrix arithmetic–geometric mean
inequality therefore applies simultaneously to every positive definite
Hermitian matrix of determinant one.

The trace below is evaluated on the touching test at the contact point.
The averaged inequality in InteriorCMA.ChartInput.mixed concerns the
Hessian of a Green average of the solution. MixedContinuous makes this
passage by spherical comparison for continuous densities. The rough
density in the Lipschitz estimate may lack lower semicontinuity.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA
open scoped ComplexOrder Topology
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

namespace PDEWeak

variable {n : ℕ} {Ω : Opens (ComplexModel n)} {u f g : ComplexModel n → ℝ}
    {x : ComplexModel n}

/-- Almost everywhere nonnegativity of the prescribed density yields
pointwise nonnegativity at each point of upper semicontinuity. -/
theorem BTSolution.nonneg_at (h : BTSolution Ω u f) (hx : x ∈ Ω)
    (hf : UpperSemicontinuousAt f x) : 0 ≤ f x := by
  by_contra! hneg
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    ((hf 0 hneg).and (Ω.isOpen.eventually_mem hx))
  have ha : ∀ᵐ y ∂volume, y ∈ Ω → 0 ≤ f y :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp h.nonnegative
  have hb : ball x r ⊆ {y | ¬ (y ∈ Ω → 0 ≤ f y)} := by
    intro y hy
    exact fun hn => (hsub hy).1.not_ge (hn (hsub hy).2)
  exact (measure_ball_pos volume x hr).not_ge
    ((measure_mono hb).trans (ae_iff.mp ha).le)

/-- The mixed trace inequality for a lower bound on the density root. -/
theorem BTSolution.viscosity_trace (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hf : LowerSemicontinuousAt f x)
    (hg : 0 ≤ g x) (hgf : g x ^ n ≤ f x)
    {ψ : ComplexModel n → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (he : ψ x = u x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ ψ y)
    (M : Herm n) (hm : M.PosDef) (hm1 : M.det = 1) :
    (n:ℝ) * g x ≤ (M * complexHessian ψ x).trace.re := by
  have hp := h.upper_psd_at hu hx hψ he hle
  have hd := h.upper_det hn hu hx hf hψ hp he hle
  exact det_to_mixed hn hp hg (hgf.trans hd) hm hm1

/-- For a continuous density, the actual nth root needs no extra sign
or positivity hypotheses. Continuity at the contact point suffices. -/
theorem BTSolution.viscosity_trace_root (h : BTSolution Ω u f) (hn : 0 < n)
    (hu : ContinuousOn u Ω) (hx : x ∈ Ω) (hf : ContinuousAt f x)
    {ψ : ComplexModel n → ℝ} (hψ : ContDiffAt ℝ 2 ψ x)
    (he : ψ x = u x) (hle : ∀ᶠ y in 𝓝 x, u y ≤ ψ y)
    (M : Herm n) (hm : M.PosDef) (hm1 : M.det = 1) :
    (n:ℝ) * InteriorCMA.root f x ≤ (M * complexHessian ψ x).trace.re := by
  have h0 := h.nonneg_at hx hf.upperSemicontinuousAt
  have hg : 0 ≤ InteriorCMA.root f x := Real.rpow_nonneg h0 _
  have hgf : InteriorCMA.root f x ^ n = f x := Real.rpow_inv_natCast_pow h0 hn.ne'
  exact h.viscosity_trace hn hu hx hf.lowerSemicontinuousAt hg hgf.le hψ he hle M hm hm1

end PDEWeak
