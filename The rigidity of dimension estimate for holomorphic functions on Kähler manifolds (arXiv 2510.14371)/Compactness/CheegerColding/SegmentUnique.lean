import PoincareLib.Geometry.Riemannian.Comparison.Volume.Polar.Assembly
import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Branch.Complete

/-!
# Uniqueness of metric interpolation off the radial cut locus

Beyond almost every endpoint a minimizing radial geodesic still minimizes
for some positive distance. Any candidate interpolation point then makes a
minimizing broken geodesic with the same outgoing leg at the endpoint. The
no-corner theorem determines its direction there, and geodesic uniqueness
determines the point. This argument applies to all interpolation times
outside one exceptional set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Poincare.VolumeComparison MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace CheegerColding

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X}

/-- A minimizing geodesic with initial speed expressed in metric units. -/
private theorem minimizing_leg (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (y z : X) :
    ∃ (α : ℝ → X) (u : EuclideanSpace ℝ (Fin n)),
      g.IsGeodesicOn α (Icc (0 : ℝ) 1) ∧ α 0 = y ∧ α 1 = z ∧
      HasDerivAt (fun t => extChartAt (𝓡 n) y (α t)) u 0 ∧
      g.tangentNorm y u = dist y z ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (α s) (α t) ≤ ENNReal.ofReal (|s - t| * g.tangentNorm y u) := by
  obtain ⟨ε, hε, α, hα, h0, h1, hmin⟩ :=
    g.exists_minimizing_geodesic_of_metricComplete hc y z
  have hmem : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hder := (hα.hasDerivAt_chart_at hmem y
    (by simpa only [h0] using mem_extChartAt_source y)).1
  have hspeed := hα.initial_tangentNorm_eq_of_edist_segment hε h0 hder hmin
  refine ⟨α, _, ?_, h0, h1, hder, ?_, ?_⟩
  · intro t ht
    exact hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [hd, ← hspeed]
    exact (ENNReal.toReal_ofReal (by exact Real.sqrt_nonneg _)).symm
  · intro s hs t ht
    rw [hmin s hs t ht, ENNReal.ofReal_mul (abs_nonneg _), hspeed]

/-- At a junction with a fixed positive outgoing leg, a minimizing incoming
leg is determined by its length alone. -/
private theorem unique_incoming_endpoint (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {y a z w : X}
    (ha : 0 < dist y a) (hz : 0 < dist y z) (heq : dist y z = dist y w)
    (hza : dist z a = dist y z + dist y a) (hwa : dist w a = dist y w + dist y a) :
    z = w := by
  obtain ⟨α, u, hα, hα0, hα1, hαd, hu, hαup⟩ := minimizing_leg hc hd y z
  obtain ⟨η, v, hη, hη0, hη1, hηd, hv, hηup⟩ := minimizing_leg hc hd y w
  obtain ⟨β, b, hβ, hβ0, hβ1, hβd, hb, hβup⟩ := minimizing_leg hc hd y a
  have hpos : 0 < g.tangentNorm y u := hu.symm ▸ hz
  have hpos' : 0 < g.tangentNorm y v := hv.symm ▸ heq ▸ hz
  have hbp : 0 < g.tangentNorm y b := hb.symm ▸ ha
  have h₁ := g.normalized_initial_eq_neg_of_minimizing_broken_geodesics y
    hα hβ hα0 hβ0 hαd hβd hpos hbp hαup hβup (by
      rw [hα1, hβ1, hu, hb, ← hza, hd, ENNReal.ofReal_toReal (g.edist_ne_top _ _)])
  have h₂ := g.normalized_initial_eq_neg_of_minimizing_broken_geodesics y
    hη hβ hη0 hβ0 hηd hβd hpos' hbp hηup hβup (by
      rw [hη1, hβ1, hv, hb, ← hwa, hd, ENNReal.ofReal_toReal (g.edist_ne_top _ _)])
  have huv : u = v := by
    have he := neg_injective (h₁.symm.trans h₂)
    rw [hu, hv, ← heq] at he
    exact (smul_right_injective _ (inv_ne_zero hz.ne')) he
  have hagree := hα.eq_nhds_on_of_initial_data hη (convex_Icc _ _).isPreconnected
    (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1) y
    (by simpa only [hα0] using mem_extChartAt_source y) (hα0.trans hη0.symm)
    (hαd.deriv.trans (huv.trans hηd.deriv.symm))
  exact hα1.symm.trans ((hagree 1 (by simp)).eq_of_nhds.trans hη1)


/-- A positive metric prolongation at the endpoint suffices for uniqueness
at every internal division ratio. -/
theorem unique_segment_of_extension (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {p y a : X}
    (ha : 0 < dist y a) (he : dist p a = dist p y + dist y a)
    {t : ℝ} (ht : t < 1) {z w : X}
    (hpz : dist p z = t * dist p y) (hzy : dist z y = (1 - t) * dist p y)
    (hpw : dist p w = t * dist p y) (hwy : dist w y = (1 - t) * dist p y) :
    z = w := by
  by_cases hpy : p = y
  · subst y
    exact (dist_eq_zero.mp (by simpa using hzy)).trans
      (dist_eq_zero.mp (by simpa using hwy)).symm
  rw [dist_comm z y] at hzy
  rw [dist_comm w y] at hwy
  apply unique_incoming_endpoint hc hd ha
    (hzy.symm ▸ mul_pos (sub_pos.mpr ht) (dist_pos.mpr hpy)) (hzy.trans hwy.symm)
  · apply le_antisymm
    · simpa only [dist_comm z y] using dist_triangle z y a
    · linarith [dist_triangle p z a]
  · apply le_antisymm
    · simpa only [dist_comm w y] using dist_triangle w y a
    · linarith [dist_triangle p w a]

variable [MeasurableSpace X] [BorelSpace X]

/-- Outside a null set in a ball, every point different from the center
admits a strictly longer minimizing segment from the center. -/
theorem ae_segment_extension (g : RiemannianMetric n X) (hn : 1 ≤ n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (Metric.ball p R), p ≠ y →
      ∃ a : X, 0 < dist y a ∧ dist p a = dist p y + dist y a := by
  have hcompact := g.isCompact_closure_ball_of_metricComplete hc p R
  obtain ⟨L, e, hL, _, he0, hed, hgeo, hcut, _, _⟩ :=
    exists_precompact_polar_volume g p hn hR hcompact
  let S := localMinimizingSet (fun v => g.edist p (e v)) R
  have hcover : e '' S = g.ball p R :=
    image_localMinimizingSet_eq_ball g p hR hcompact L e hL he0 hed (fun v hv => (hgeo v hv).1)
  have hgood : ∀ᵐ y ∂g.volumeMeasure, y ∉ e '' terminalRadialPoints S R := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hcut
  apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
  filter_upwards [hgood] with y hy hyball hpy
  have hyS : y ∈ e '' S := by
    rw [hcover]
    change g.edist p y < ENNReal.ofReal R
    rw [ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top p y), ← hd, dist_comm]
    exact hyball
  obtain ⟨v, hv, rfl⟩ := hyS
  have hv0 : v ≠ 0 := fun he => hpy (he ▸ he0.symm)
  have hpos := norm_pos_iff.mpr hv0
  obtain ⟨q, hq, hqR, hqS⟩ :
      ∃ q : ℚ, 1 < (q : ℝ) ∧ (q : ℝ) * ‖v‖ < R ∧ (q : ℝ) • v ∈ S := by
    by_contra h
    apply hy
    refine ⟨v, ⟨hv, hv0, mem_iInter.mpr ?_⟩, rfl⟩
    intro q' hq'
    exact h ⟨q', hq'⟩
  have hq0 : 0 ≤ (q : ℝ) := zero_le_one.trans hq.le
  have hγ : g.IsGeodesicOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) (q : ℝ)) := by
    intro t ht
    apply (hgeo v hv.1).1 t
    change t • v ∈ Metric.ball 0 R
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 hpos.le).trans_lt hqR
  have hupper := edist_le_of_geodesic_speed_Icc g hγ (C := ‖v‖)
    (fun t ht => (tangentNorm_eq_of_mem_Icc g hγ ht (left_mem_Icc.mpr hq0)).trans
      ((hgeo v hv.1).2 0 (by simp)).1)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) (q : ℝ) from ⟨zero_le_one, hq.le⟩)
    (right_mem_Icc.mpr hq0)
  let a := e ((q : ℝ) • v)
  have hdist : dist p (e v) = ‖v‖ := by
    rw [hd, show g.edist p (e v) = ENNReal.ofReal ‖v‖ from hv.2,
      ENNReal.toReal_ofReal hpos.le]
  have hadist : dist p a = (q : ℝ) * ‖v‖ := by
    rw [hd, show g.edist p a = ENNReal.ofReal ‖(q : ℝ) • v‖ from hqS.2,
      ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, Real.norm_of_nonneg hq0]
  have hrem : dist (e v) a ≤ ((q : ℝ) - 1) * ‖v‖ := by
    rw [hd, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hq.le) hpos.le),
      ENNReal.ofReal_toReal (g.edist_ne_top _ _)]
    simpa only [one_smul, abs_of_nonpos (sub_nonpos.mpr hq.le), neg_sub, a] using hupper
  have htri := dist_triangle p (e v) a
  exact ⟨a, by linarith [mul_pos (sub_pos.mpr hq) hpos], by linarith⟩

/-- The exceptional set in the endpoint is independent of the fraction and
of the two candidate interpolation points. -/
theorem ae_unique_segment (g : RiemannianMetric n X) (hn : 1 ≤ n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ y ∂g.volumeMeasure.restrict (Metric.ball p R),
      ∀ t : ℝ, 0 < t → t < 1 → ∀ z w : X,
        dist p z = t * dist p y → dist z y = (1 - t) * dist p y →
        dist p w = t * dist p y → dist w y = (1 - t) * dist p y → z = w := by
  filter_upwards [ae_segment_extension g hn hc hd p R hR] with y hy t _ ht z w hpz hzy hpw hwy
  by_cases hpy : p = y
  · subst y
    exact (dist_eq_zero.mp (by simpa using hzy)).trans
      (dist_eq_zero.mp (by simpa using hwy)).symm
  obtain ⟨a, ha, he⟩ := hy hpy
  exact unique_segment_of_extension hc hd ha he ht hpz hzy hpw hwy

end CheegerColding
