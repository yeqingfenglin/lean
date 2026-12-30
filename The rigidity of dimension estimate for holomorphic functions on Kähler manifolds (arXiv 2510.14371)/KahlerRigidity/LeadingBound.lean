import KahlerRigidity.DirectionalJets
import KahlerRigidity.NullTangent
import PoincareLib.Geometry.Riemannian.Comparison.Injectivity.Radius.TwoGeodesics

/-!
# A norm bound for the leading jet in every unit direction

Use a geodesic with the prescribed initial velocity. The distance from
the center is bounded by the radial parameter. The Taylor remainder
divided by the parameter to the order of vanishing therefore tends to
zero. No maximality of the chosen direction is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT PoincareMT.RiemannianMetric Filter MvPolynomial
open scoped Topology Manifold ContDiff Bundle ENNReal

namespace KahlerRigidity

namespace AnalyticCoordinates

open private eval_piece series piece from KahlerRigidity.Taylor
open private leading_remainder from KahlerRigidity.DirectionalJets

variable {σ Y : Type*} [Fintype σ] [MetricSpace Y]
  {A : Subalgebra ℂ (Y → ℂ)} {p : Y} (c : AnalyticCoordinates σ A p)

/-- An upper power bound also controls the leading form along a family
whose distance to the center is at most the scaling parameter. -/
theorem leading_norm_le {d : ℕ} (f : A) (ho : HasOrder c.taylor f d)
    {x : ℕ → Y} {r : ℕ → ℝ} {v : σ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ y, ‖f.val y‖ ≤ C * dist p y ^ d)
    (hr : Tendsto r atTop (𝓝 0)) (hrpos : ∀ i, 0 < r i)
    (hdis : ∀ i, dist p (x i) ≤ r i)
    (hv : Tendsto (fun i => (r i : ℂ)⁻¹ • c.coord (x i)) atTop (𝓝 v)) :
    ‖eval v (c.term d f)‖ ≤ C := by
  let w (i : ℕ) := (r i : ℂ)⁻¹ • c.coord (x i)
  have hx : Tendsto x atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with i hi
    rw [dist_comm]
    exact (hdis i).trans_lt hi
  obtain ⟨M,hM,hrem⟩ := leading_remainder c f ho
  have hl := ((MvPolynomial.continuous_eval (c.term d f)).continuousAt.tendsto.comp hv).norm
  have hl' : Tendsto (fun i => C + M * r i) atTop (𝓝 C) := by
    simpa only [mul_zero, add_zero] using (hr.const_mul M).const_add C
  apply le_of_tendsto_of_tendsto hl hl'
  filter_upwards [hx.eventually hrem] with i hi
  have hp := hrpos i
  have hw : (r i : ℂ) • w i = c.coord (x i) :=
    smul_inv_smul₀ (by exact_mod_cast hp.ne') _
  have hs : ‖eval (c.coord (x i)) (c.term d f)‖ =
      r i ^ d * ‖eval (w i) (c.term d f)‖ := by
    change ‖eval _ (piece c f d)‖ = _ * ‖eval _ (piece c f d)‖
    rw [eval_piece, eval_piece, ← hw]
    rw [(series c f d).map_smul_univ (fun _ => (r i : ℂ)) (fun _ => w i)]
    simp [Real.norm_eq_abs, abs_of_pos hp]
  change ‖eval (w i) (c.term d f)‖ ≤ C + M * r i
  apply le_of_mul_le_mul_left _ (pow_pos hp d)
  rw [← hs]
  have hb := ((neg_le_abs _).trans ((abs_norm_sub_norm_le (f.val (x i))
    (eval (c.coord (x i)) (c.term d f))).trans hi)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hdis i) (d+1)) hM)
  have hf := (hbound (x i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hdis i) d) hC)
  rw [pow_succ] at hb
  linarith only [hb,hf]

end AnalyticCoordinates

namespace Liu.ParallelComplexStructure

open private exponential_first_jet scaled_differences from KahlerRigidity.NullTangent

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D)

/-- The leading homogeneous form is bounded by the growth constant
on the image of the Riemannian unit sphere under the chart derivative. -/
theorem leading_bound (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {q : X} {d : ℕ} {C : ℝ} (f : holomorphicAlgebra n (X := X))
    (ho : HasOrder (K.coordinates ha hd q).taylor f d)
    (hC : 0 < C) (hbound : ∀ x, ‖f.val x‖ ≤ C * dist q x ^ d)
    (u : TangentSpace (𝓡 m) q) (hu : g.inner q u u = 1) :
    ‖eval (mvfderiv (𝓡 m) (chartAt (Fin n → ℂ) q) q u)
      ((K.coordinates ha hd q).term d f)‖ ≤ C := by
  let r : ℕ → ℝ := fun i => 1 / (i + 1 : ℝ)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (i : ℕ) : 0 < r i := by unfold r; positivity
  let v : EuclideanSpace ℝ (Fin m) := u
  let x (i : ℕ) := g.globalExponential hc q (r i • v)
  have hdis (i : ℕ) : dist q (x i) ≤ r i := by
    have hn : g.tangentNorm q (r i • v) = r i := by
      change Real.sqrt (g.inner q (r i • u) (r i • u)) = _
      rw [map_smul, map_smul, smul_apply, hu, smul_eq_mul, smul_eq_mul, mul_one,
        ← pow_two, Real.sqrt_sq (hp i).le]
    have h := g.edist_globalGeodesic_le_tangentNorm hc q (r i • v)
      (s := 0) (t := 1) (by simp) (by simp)
    rw [(g.globalGeodesic_spec hc q (r i • v)).2.1, hn] at h
    have he : g.edist q (x i) ≤ ENNReal.ofReal (r i) := by
      simpa only [x, globalExponential, zero_sub, abs_neg, abs_one, one_mul] using h
    rw [hd]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (hp i).le)
  apply (K.coordinates ha hd q).leading_norm_le f ho hC.le hbound hr hp hdis
  let c := chartAt (Fin n → ℂ) q
  obtain ⟨h₀,hj⟩ := exponential_first_jet hc q (c := c) (ha q).1
  have hlim := scaled_differences hj hp hr (tendsto_const_nhds (x := v))
  apply hlim.congr'
  filter_upwards with i
  change (r i)⁻¹ • (c (x i) - c (g.globalExponential hc q 0)) =
    (r i : ℂ)⁻¹ • (c (x i) - c q)
  rw [h₀, ← Complex.ofReal_inv, Complex.coe_smul]

end Liu.ParallelComplexStructure

end KahlerRigidity
