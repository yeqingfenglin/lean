import InteriorCMA.FixedMean
import InteriorCMA.Monotonicity

/-!
# The upper semicontinuous representative of the density root

Take the infimum of all admissible corrected ball averages. Fixed-radius
continuity gives upper semicontinuity. The distributional inequality and
Lebesgue differentiation identify the representative almost everywhere.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Metric Set MeasureTheory Filter
open scoped Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace InteriorCMA.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x o : E} {r s L m : ℝ} {g : E → ℝ}

def corrected (o : E) (g : E → ℝ) (L r : ℝ) (x : E) :=
  ballMean (extendZero o g) r x + L*r^2/(2*((Module.finrank ℝ E:ℝ)+2))

def values (o : E) (g : E → ℝ) (L : ℝ) (x : E) : Set ℝ :=
  (fun r => corrected o g L r x) '' {r | 0 < r ∧ dist x o + r < 2}

def representative (o : E) (g : E → ℝ) (L : ℝ) (x : E) :=
  sInf (values o g L x)

structure Data (o : E) (g : E → ℝ) (m L : ℝ) : Prop where
  int : IntegrableOn g (ball o 2) volume
  floor : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ g z
  nonneg : 0 ≤ L
  laplace : Lower o g L

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contained (h : dist x o + s < 2) :
    closedBall x s ⊆ ball o 2 := by
  intro y hy
  exact mem_ball.mpr (by linarith [dist_triangle y x o, mem_closedBall.mp hy])

theorem values_nonempty (g : E → ℝ) (L : ℝ) (hx : x ∈ ball o 2) :
    (values o g L x).Nonempty := by
  refine ⟨_,(2-dist x o)/2,?_,rfl⟩
  have h := mem_ball.mp hx
  exact ⟨by linarith, by linarith⟩

theorem Data.bound (h : Data o g m L) (x : E) : m ∈ lowerBounds (values o g L x) := by
  rintro _ ⟨r,⟨hr,hs⟩,rfl⟩
  simp only [corrected,inside_mean g hr (contained hs)]
  have hL := h.nonneg
  exact (le_ballMean_of_ae hr (contained hs) h.int h.floor).trans
    (le_add_of_nonneg_right (by positivity))

theorem Data.pointwise (h : Data o g m L) (hx : x ∈ ball o 2) :
    m ≤ representative o g L x :=
  le_csInf (values_nonempty g L hx) (h.bound x)

theorem Data.upper (h : Data o g m L) (hs : 0 < s) (hsub : dist x o+s < 2) :
    representative o g L x ≤ corrected o g L s x :=
  csInf_le (s := values o g L x) ⟨m,h.bound x⟩ ⟨s,⟨hs,hsub⟩,rfl⟩

theorem Data.usc (h : Data o g m L) (hx : x ∈ ball o 2) :
    UpperSemicontinuousAt (representative o g L) x := by
  intro b hb
  obtain ⟨_,⟨s,⟨hs,hsub⟩,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (values_nonempty g L hx) hb
  have hc : Continuous (corrected o g L s) :=
    (continuous_ball_mean (extend_integrable h.int) hs).add continuous_const
  have hr : Continuous (fun z => dist z o+s) := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (gt_mem_nhds hlt),
    (hr.tendsto x).eventually (gt_mem_nhds hsub)] with z hz hzr
  exact (h.upper hs hzr).trans_lt hz

theorem Data.measurable (h : Data o g m L) : Measurable (representative o g L) := by
  apply measurable_of_restrict_of_restrict_compl (measurableSet_ball (x := o) (ε := 2))
  · apply UpperSemicontinuous.measurable
    rw [upperSemicontinuousOn_iff_restrict]
    exact fun z hz => (h.usc hz).upperSemicontinuousWithinAt _
  · have he : (ball o 2)ᶜ.domRestrict (representative o g L) = fun _ => (0:ℝ) := by
      ext z
      have hz : 2 ≤ dist (z:E) o := not_lt.mp (fun h => z.property (mem_ball.mpr h))
      have hempty : {r : ℝ | 0 < r ∧ dist (z:E) o + r < 2} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq,mem_empty_iff_false,iff_false]
        rintro ⟨hr,hr'⟩
        linarith
      change sInf (values o g L (z:E)) = 0
      simp [values,hempty]
    rw [he]
    exact measurable_const

theorem Data.corrected_mono [Nontrivial E] (h : Data o g m L)
    (hr : 0 < r) (hrs : r ≤ s) (hs : dist x o + s < 2) :
    corrected o g L r x ≤ corrected o g L s x := by
  unfold corrected
  rw [inside_mean g hr (contained (by linarith)),inside_mean g (hr.trans_le hrs) (contained hs)]
  exact h.laplace.ball_mono h.int h.nonneg hr hrs (contained hs)

theorem Data.canonical_limit [Nontrivial E] (h : Data o g m L) (hx : x ∈ ball o 2) :
    Tendsto (fun r => corrected o g L r x) (𝓝[>] 0) (𝓝 (representative o g L x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hpos : 0 < 2-dist x o := sub_pos.mpr (mem_ball.mp hx)
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    exact hb.trans_le (h.upper hr.1 (by linarith [hr.2]))
  intro b hb
  obtain ⟨_,⟨s,⟨hs,hsub⟩,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (values_nonempty g L hx) hb
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  exact (h.corrected_mono hr.1 hr.2.le hsub).trans_lt hlt

theorem Data.ae_eq [Nontrivial E] (h : Data o g m L) :
    representative o g L =ᵐ[volume.restrict (ball o 2)] g := by
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (ae_ball_mean (extend_integrable h.int))] with y hy hv
  have hzero : Tendsto (fun r : ℝ => L*r^2/(2*((Module.finrank ℝ E:ℝ)+2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => L*r^2/(2*((Module.finrank ℝ E:ℝ)+2))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he := tendsto_nhds_unique (h.canonical_limit hy) (hv.add hzero)
  simpa [extendZero,hy] using he

theorem Data.ball_lower [Nontrivial E] (h : Data o g m L)
    (hs : 0 < s) (hsub : dist x o + s < 2) :
    representative o g L x - L*s^2/(2*((Module.finrank ℝ E:ℝ)+2)) ≤
      ballMean (representative o g L) s x := by
  have hi := h.upper hs hsub
  unfold corrected at hi
  rw [inside_mean g hs (contained hsub)] at hi
  have he : ballMean (representative o g L) s x = ballMean g s x := by
    rw [ballMean_eq_setAverage _ _ hs,ballMean_eq_setAverage _ _ hs,setAverage_eq,setAverage_eq]
    congr 1
    exact integral_congr_ae (ae_mono (Measure.restrict_mono (contained hsub) le_rfl) h.ae_eq)
  rw [he]
  linarith

theorem Data.toRootMean {n : ℕ} [NeZero n] {o : ComplexModel n} {g : ComplexModel n → ℝ}
    {I : ℝ} (h : Data o g m L) (hm : 0 ≤ m) (hmass : (∫ z in ball o 2, g z) ≤ I)
    (a : ℝ) : RootMeanData o (representative o g L) a m L I := by
  refine ⟨h.measurable,fun z hz => hm.trans (h.pointwise hz),
    Integrable.congr h.int h.ae_eq.symm,?_,?_,?_⟩
  · exact (integral_congr_ae h.ae_eq).le.trans hmass
  · exact ae_restrict_of_forall_mem measurableSet_ball fun _ hz => h.pointwise hz
  intro z hz s hs hs1
  have hd : Module.finrank ℝ (ComplexModel n) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  have hh := h.ball_lower hs (show dist z o+s < 2 by linarith [mem_ball.mp hz])
  rw [hd,Nat.cast_mul,Nat.cast_ofNat,
    show 2*(2*(n:ℝ)+2) = 4*((n:ℝ)+1) by ring] at hh
  exact hh

end InteriorCMA.Density
