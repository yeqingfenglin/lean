import KahlerRigidity.LinearIsometry
import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Radius.TwoGeodesics

/-!
# Radial distances on the complete exponential of a curve

The time-one exponential decreases distance from the origin, and every
point has a minimizing parameter. These properties need completeness
alone and can be used before proving injectivity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT PoincareMT.RiemannianMetric Set
open scoped Manifold ContDiff ENNReal

namespace KahlerRigidity

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {g : RiemannianMetric 2 X}

/-- A minimizing geodesic determines a preimage of minimal norm. -/
theorem exponential_distances (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (q : X) (L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : ∀ v w : ℂ, g.inner q (L v) (L w) = inner ℝ v w) :
    let F := g.globalExponential hc q ∘ L
    (∀ z, dist q (F z) ≤ ‖z‖) ∧ ∀ y, ∃ z, F z = y ∧ ‖z‖ = dist q y := by
  intro F
  have hnorm (z : ℂ) : g.tangentNorm q (L z) = ‖z‖ := by
    unfold tangentNorm
    rw [hL, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · intro z
    have h := g.edist_globalGeodesic_le_tangentNorm hc q (L z)
      (s := 0) (t := 1) (by simp) (by simp)
    rw [(g.globalGeodesic_spec hc q (L z)).2.1, hnorm] at h
    have he : g.edist q (F z) ≤ ENNReal.ofReal ‖z‖ := by
      simpa only [F, Function.comp_apply, globalExponential, zero_sub, abs_neg, abs_one,
        one_mul] using h
    rw [hd]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  · intro y
    obtain ⟨ε, hε, γ, hγ, h₀, h₁, hmin⟩ :=
      g.exists_minimizing_geodesic_of_metricComplete hc q y
    have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
    have hv := (hγ.hasDerivAt_chart_at h0 q
      (by simpa only [h₀] using mem_extChartAt_source q)).1
    have hseg : g.IsGeodesicOn γ (Icc (0 : ℝ) 1) := by
      intro t ht
      exact hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hparam : ∃ v : EuclideanSpace ℝ (Fin 2),
        g.globalExponential hc q v = y ∧ g.tangentNorm q v = dist q y := by
      refine ⟨_, (g.globalExponential_eq_endpoint hc q _ hseg h₀ hv).trans h₁, ?_⟩
      rw [hd, ← hγ.initial_tangentNorm_eq_of_edist_segment hε h₀ hv hmin]
      exact (ENNReal.toReal_ofReal (show 0 ≤ g.tangentNorm q _ from Real.sqrt_nonneg _)).symm
    obtain ⟨v,he,hn⟩ := hparam
    refine ⟨L.symm v, ?_, ?_⟩
    · simpa only [F, Function.comp_apply, L.apply_symm_apply] using he
    · rw [← hnorm, L.apply_symm_apply, hn]

end KahlerRigidity
