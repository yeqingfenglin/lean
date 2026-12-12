import HessianEstimates.ABP

/-!
# The weighted Hölder step in Section 3

At a fixed level, `v` is the excess over the level and `μ` includes the
density F. The functions `z j` are the nonnegative barriers after factoring
out the scalar power of the approximated excess integral. They may all be
different. Only the scalar coefficients have to converge.
-/

noncomputable section
namespace HessianEstimates
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Set X}
  {p D k : ℝ} {v : X → ℝ}

/-- Hölder against the constant function one, on a weighted superlevel set. -/
theorem weighted_holder (hfin : μ V ≠ ∞) (hp : 1 < p)
    {z : X → ℝ} (hn : 0 ≤ᵐ[μ.restrict V] z)
    (hz : MemLp z (ENNReal.ofReal p) (μ.restrict V)) :
    (∫ x in V, z x ∂μ) ≤ (∫ x in V, z x ^ p ∂μ) ^ (1 / p) * μ.real V ^ (1 - 1 / p) := by
  let _ : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_restrict.mpr hfin
  have hc := Real.HolderConjugate.conjExponent hp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc hn
    (ae_of_all _ (fun _ => zero_le_one)) hz (memLp_const (1 : ℝ))
  have he : 1 / Real.conjExponent p = 1 - 1 / p := by
    have hh := (Real.holderConjugate_iff.mp hc).2
    rw [one_div, one_div]
    linarith
  simpa only [mul_one, Real.one_rpow, setIntegral_const, smul_eq_mul, he] using h

/-- Input supplied by the pointwise auxiliary comparison and uniform
weighted Lᵖ controls. The coefficient sequence models A(s,j). -/
def BarrierFamily (μ : Measure X) (V : Set X) (v : X → ℝ) (k p D : ℝ) : Prop :=
  ∃ (a : ℕ → ℝ) (z : ℕ → X → ℝ),
    Tendsto a atTop (𝓝 (∫ x in V, v x ∂μ)) ∧
    ∀ j, 0 ≤ a j ∧ 0 ≤ᵐ[μ.restrict V] z j ∧
      MemLp (z j) (ENNReal.ofReal p) (μ.restrict V) ∧
      (∫ x in V, z j x ^ p ∂μ) ^ (1 / p) ≤ D ∧
      (v ≤ᵐ[μ.restrict V] fun x => a j ^ (1 / (k + 1)) * z j x)

/-- The nonlinear integral inequality, with the power of the weighted
volume obtained by Hölder before passing to the limit. -/
theorem moment_of_barriers (hfin : μ V ≠ ∞) (hk : 0 < k) (hp : 1 < p)
    (hi : IntegrableOn v V μ) (hf : BarrierFamily μ V v k p D) :
    (∫ x in V, v x ∂μ) ≤ (∫ x in V, v x ∂μ) ^ (1 / (k + 1)) *
      (D * μ.real V ^ (1 - 1 / p)) := by
  let _ : IsFiniteMeasure (μ.restrict V) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨a, z, ha, h⟩ := hf
  apply ge_of_tendsto' ((ha.rpow_const (Or.inr (by positivity : 0 ≤ 1 / (k + 1)))).mul_const _)
  intro j
  obtain ⟨han, hn, hz, hb, hpt⟩ := h j
  have hint := (hz.integrable (ENNReal.one_le_ofReal.mpr hp.le)).const_mul (a j ^ (1 / (k + 1)))
  have hle := integral_mono_ae hi.integrable hint hpt
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left ((weighted_holder hfin hp hn hz).trans
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg measureReal_nonneg _)))
      (Real.rpow_nonneg han _))

namespace Classical

/-- Combination of the weighted Hölder inequality, De Giorgi iteration
and the approximation limit, on the boundary-relative integration set. -/
theorem abp_of_barriers {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hk : 0 < k) {Φ : ℝ → ℝ} {p D M L b : ℝ}
    (hp : (k:ℝ)+1 < p) (hD : 0 < D)
    {N : ℕ → ℝ} {μ : ℕ → Measure (Space n)} {ψ : ℕ → Space n → ℝ}
    (hb : b = sSup (u '' frontier Ω))
    (hn : Tendsto N atTop (𝓝 (∫ x in region Ω k u b,
      S k (-u) x * Φ (Real.log (S k (-u) x)))))
    (hfin : ∀ i, μ i Ω ≠ ⊤) (hm : ∀ i, (μ i).real Ω ≤ M)
    (hsupp : ∀ i V, V ⊆ Ω → IsOpen V → V.Nonempty → 0 < μ i V)
    (hψ : ∀ i, ∀ x ∈ Ω, 0 ≤ ψ i x)
    (hc : ∀ i, ContinuousOn ((fun x => u x - b) + ψ i) Ω)
    (hf : ∀ i, ∀ s ≥ L * N i ^ (k:ℝ)⁻¹,
      let w := (fun x => u x - b) + ψ i
      let V := above Ω w s
      IntegrableOn (fun x => w x - s) V (μ i) ∧
      BarrierFamily (μ i) V (fun x => w x - s) k p D) :
    let δ := (1 - 1/p)*(((k:ℝ)+1)/k)-1
    sSup (u '' Ω) ≤ sSup (u '' frontier Ω) +
      2 * D^(((k:ℝ)+1)/k) * M^δ / (1 - (2:ℝ)^(-δ)) +
      L * (∫ x in region Ω k u b, S k (-u) x * Φ (Real.log (S k (-u) x))) ^ (k:ℝ)⁻¹ := by
  apply abp_of_moments hΩ hne hk hp hD hb hn hfin hm hsupp hψ hc
  intro i s hs
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hi, hbar⟩ := hf i s hs
  exact ⟨hi, moment_of_barriers (measure_ne_top_of_subset inter_subset_left (hfin i))
    hk' (by linarith) hi hbar⟩

end Classical
end HessianEstimates

