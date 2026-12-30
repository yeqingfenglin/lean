/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Comparison/Synge/Variation/Index.lean.
-/
import PoincareLib.Geometry.Riemannian.Comparison.Synge.Variation.Index

/-!
# Upper supports for two moving endpoints

The energies of Synge's finite chart variation dominate half the squared
distance along the moving endpoints. Their second derivative is the
integral of the intrinsic index density on the central segment. Neither
the endpoints nor their mutual distance are held fixed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Envelope

open Synge CoordinateExponential ConnectionVariation ConnectionAlongCurve ConjugateVariation

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {n : ℕ} {M : Type*} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ η₀ η₁ : ℝ → M}
  {V : ℝ → EuclideanSpace ℝ (Fin n)}

theorem energy_support
    (R : GeodesicVariation g γ V 0 1 η₀ η₁) (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {I : Set ℝ} (hsub : Icc 0 1 ⊆ I) (hgeo : g.IsGeodesicOn γ I)
    (hV : ∀ t ∈ I, ContDiffAt ℝ ∞ (chartField γ (γ t) V) t)
    {C : ℝ} (hC : 0 < C)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, g.tangentNorm (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C)
    (hstart : dist (η₀ 0) (η₁ 0) = C) :
    IntervalIntegrable (intrinsicIndexIntegrand g D γ V) MeasureTheory.volume 0 1 ∧
      ∃ E : ℝ → ℝ, E 0 = 1/2 * C ^ 2 ∧
        (∀ᶠ s in 𝓝 (0:ℝ), 1/2 * (dist (η₀ s) (η₁ s))^2 ≤ E s) ∧
        (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ E s) ∧
        HasDerivAt (deriv E) (∫ t in (0:ℝ)..1, intrinsicIndexIntegrand g D γ V t) 0 := by
  classical
  let B := fun i => g.pullbackCoefficients (extChartAt (𝓡 n) (R.β i)).symm
  let A := fun i => christoffelBilinear (B i)
  let E := fun i s => ∫ t in (R.τ i)..(R.τ (i + 1)), energyDensity (B i) (R.u i) (0, 1) (s, t)
  have hτ (i : ℕ) (_hi : i < R.N) : R.τ i ≤ R.τ (i + 1) := (R.strict i).le
  have hG (i : ℕ) : ContDiffOn ℝ 2 (B i) (extChartAt (𝓡 n) (R.β i)).target :=
    (g.contDiffOn_chartCoefficients (R.β i)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hA (i : ℕ) : ContDiffOn ℝ 1 (A i) (extChartAt (𝓡 n) (R.β i)).target := by
    intro x hx
    have hAx : ContDiffAt ℝ ∞ (A i) x := contDiffAt_christoffelBilinear
      ((g.contDiffOn_chartCoefficients (R.β i)).contDiffAt
        ((isOpen_extChartAt_target (R.β i)).mem_nhds hx))
      (g.isInvertible_chartCoefficients (R.β i) hx)
    exact (hAx.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).contDiffWithinAt
  have htube (i : ℕ) (hi : i < R.N) :
      ∀ p ∈ Ioo (-R.ε) R.ε ×ˢ Ioo (R.τ i - R.ε) (R.τ (i + 1) + R.ε),
        R.u i p ∈ (extChartAt (𝓡 n) (R.β i)).target := by
    intro p hp
    exact R.tube i hi p ⟨hp.1,
      ⟨by linarith [hp.2.1, R.ε_le_ρ], by linarith [hp.2.2, R.ε_le_ρ]⟩⟩
  have hzero (i : ℕ) (hi : i < R.N) (t : ℝ) (ht : t ∈ Icc (R.τ i) (R.τ (i + 1))) :
      energyDensity (B i) (R.u i) (0, 1) (0, t) = (1 / 2 : ℝ) * C ^ 2 := by
    rw [energyDensity_eq_half_tangentNorm_sq g (R.β i)
      ((hgeo.contMDiffAt (hsub (R.time_subset hi ht))).mdifferentiableAt one_ne_zero)
      (R.source hi ht) ((R.smooth i hi).differentiable (by norm_num) _) (R.base i hi t ht),
      hspeed t (R.time_subset hi ht)]
  have hjunction : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i < R.N,
      (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
      (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
    have hfinite : ∀ i ∈ Finset.range R.N, ∀ᶠ s in 𝓝 (0 : ℝ),
        (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ i)) = R.η i s ∧
        (extChartAt (𝓡 n) (R.β i)).symm (R.u i (s, R.τ (i + 1))) = R.η (i + 1) s := by
      intro i hi
      filter_upwards [R.junction_left i (Finset.mem_range.mp hi),
        R.junction_right i (Finset.mem_range.mp hi)] with s hs hs'
      exact ⟨hs.1 ▸ (extChartAt (𝓡 n) (R.β i)).left_inv hs.2,
        hs'.1 ▸ (extChartAt (𝓡 n) (R.β i)).left_inv hs'.2⟩
    simpa only [Finset.mem_range] using (eventually_all_finset (Finset.range R.N)).mpr hfinite
  have hfirst (i : ℕ) (hi : i < R.N) (s : ℝ) (hs : s ∈ Ioo (-R.ε) R.ε) :
      HasDerivAt (E i) (deriv (E i) s) s := by
    exact (hasDerivAt_pieceEnergy (hτ i hi) R.ε_pos (hG i) (R.smooth i hi)
      (htube i hi) hs).differentiableAt.hasDerivAt
  have hsecond (i : ℕ) (hi : i < R.N) :
      HasDerivAt (deriv (E i))
        (∫ t in (R.τ i)..(R.τ (i + 1)), chartIndexIntegrand (B i) (A i) (R.u i) t) 0 := by
    apply hasDerivAt_deriv_pieceEnergy_chartIndexIntegrand (hτ i hi) R.ε_pos
      (isOpen_extChartAt_target (R.β i)) (fun _ _ _ => g.symm _ _ _)
      (christoffelBilinear_chart_symm g (R.β i))
      (fun _ hx => isMetricCompatibleAt_chartCoefficients g (R.β i) hx)
      (hG i) (hA i) (R.smooth i hi) (htube i hi)
    · intro t ht
      exact covDerivAlong_fderiv_eq_zero_of_geodesic g (R.β i) hgeo
        (hsub (R.time_subset hi ht)) (R.source hi ht)
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
        (R.base i hi t ht)
    · exact covDerivAlong_fderiv_eq_zero_of_geodesic g (R.β i) (R.junction_geodesic i)
        ⟨by linarith [R.δ_pos i], R.δ_pos i⟩ (R.junction_left i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ i)))
        ((R.junction_left i hi).mono fun _ h => h.1)
    · exact covDerivAlong_fderiv_eq_zero_of_geodesic g (R.β i) (R.junction_geodesic (i + 1))
        ⟨by linarith [R.δ_pos (i + 1)], R.δ_pos (i + 1)⟩
        (R.junction_right i hi).self_of_nhds.2
        (((R.smooth i hi).of_le (by norm_num)).contDiffAt)
        (fun s => (hasDerivAt_id s).prodMk (hasDerivAt_const s (R.τ (i + 1))))
        ((R.junction_right i hi).mono fun _ h => h.1)
  have hint := R.index_integrable D hsub hgeo hV
  have hint' := IntervalIntegrable.trans_iterate hint
  rw [R.left,R.right] at hint'
  refine ⟨hint',fun s => ∑ i ∈ Finset.range R.N, E i s,?_,?_,?_,?_⟩
  · have hsum : ∑ i ∈ Finset.range R.N, (R.τ (i+1) - R.τ i) = 1 := by
      rw [Finset.sum_range_sub,R.right,R.left,sub_zero]
    calc
      _ = ∑ i ∈ Finset.range R.N, (R.τ (i+1) - R.τ i) * (1/2 * C ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        apply intervalIntegral.integral_congr
        intro t ht
        exact hzero i (Finset.mem_range.mp hi) t
          (by simpa only [uIcc_of_le (hτ i (Finset.mem_range.mp hi))] using ht)
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  · have hdist : ContinuousAt (fun s => dist (η₀ s) (η₁ s)) 0 := by
      have hc (i : ℕ) : ContinuousAt (R.η i) 0 :=
        ((R.junction_geodesic i).contMDiffAt ⟨by linarith [R.δ_pos i],R.δ_pos i⟩).continuousAt
      have h₀ := hc 0
      have h₁ := hc R.N
      rw [R.endpoint_left] at h₀
      rw [R.endpoint_right] at h₁
      exact h₀.dist h₁
    have hpos : ∀ᶠ s in 𝓝 (0:ℝ), 0 < dist (η₀ s) (η₁ s) :=
      hdist.eventually (lt_mem_nhds (hC.trans_eq hstart.symm))
    filter_upwards [hjunction,hpos,Ioo_mem_nhds (neg_neg_of_pos R.ε_pos) R.ε_pos]
      with s hs hp hε
    have hlow : ENNReal.ofReal ((R.τ R.N - R.τ 0) * dist (η₀ s) (η₁ s)) ≤
        g.edist (R.η 0 s) (R.η R.N s) := by
      rw [R.left,R.right,R.endpoint_left,R.endpoint_right,sub_zero,one_mul,hd]
      exact ENNReal.ofReal_toReal_le
    have he := Poincare.VolumeComparison.Conjugate.sum_chartEnergy_ge_of_endpoint_distance_lower_bound
      g R.τ R.β R.u (fun i => R.η i s) hp hτ R.smooth
      (fun i hi t ht => R.tube i hi (s,t) ⟨hε,⟨by linarith [ht.1,R.ρ_pos],
        by linarith [ht.2,R.ρ_pos]⟩⟩)
      (fun i hi => (hs i hi).1) (fun i hi => (hs i hi).2) hlow
    rw [R.right,R.left,sub_zero,mul_one] at he
    exact he
  · filter_upwards [Ioo_mem_nhds (neg_neg_of_pos R.ε_pos) R.ε_pos] with s hs
    exact DifferentiableAt.fun_sum fun i hi => (hfirst i (Finset.mem_range.mp hi) s hs).differentiableAt
  · have h := hasDerivAt_deriv_sum R.ε_pos hfirst hsecond
    have hi := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [R.left,R.right] at hi
    rw [← hi]
    convert h using 1
    apply Finset.sum_congr rfl
    intro i hi
    apply intervalIntegral.integral_congr
    intro t ht
    have hi' := Finset.mem_range.mp hi
    have ht' : t ∈ Icc (R.τ i) (R.τ (i + 1)) := by
      simpa only [uIcc_of_le (R.strict i).le] using ht
    have hqt := Conjugate.Realization.contMDiffAt_of_isGeodesicOn hgeo
      (hsub (R.time_subset hi' ht'))
    have hVa := contDiffAt_chartField_change hqt (mem_extChartAt_source _) (R.source hi' ht')
      (hV t (hsub (R.time_subset hi' ht')))
    exact (chartIndexIntegrand_eq_intrinsic g D (R.β i) hqt (R.source hi' ht')
      (hVa.differentiableAt (by simp))
      (((R.smooth i hi').of_le (by norm_num)).contDiffAt)
      (R.base i hi' t ht') (R.field i hi' t ht')).symm

end KahlerRigidity.Liu.ParallelComplexStructure.Envelope
