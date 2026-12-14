import KahlerRigidity.CheegerColding.DimensionRigidity

/-!
# The volume hypothesis in Liu's uniformization theorem

Bishop–Gromov monotonicity identifies the asymptotic volume ratio with
the optimal lower bound at every center and every scale. We retain the
unnormalized ratio, so Euclidean space has the volume of its unit ball
as its limiting constant.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity

section MetricMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {n : ℕ} {p : X} {c : ℝ}

/-- A positive Euclidean lower growth rate forces the space to be unbounded.
No local finiteness assumption is needed with the real-valued ball volumes. -/
theorem MaximalVolumeGrowth.unbounded (hvol : MaximalVolumeGrowth μ n) (hn : 0 < n) :
    ¬ Bornology.IsBounded (Set.univ : Set X) := by
  obtain ⟨p,c,hc,h⟩ := hvol
  intro hb
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball p).mp hb
  have ht : Tendsto (fun r : ℝ => c * r^(2*n)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2*n ≠ 0)).const_mul_atTop hc
  obtain ⟨r,⟨hr,hRr⟩,hbig⟩ := (((eventually_gt_atTop (0:ℝ)).and
    (eventually_ge_atTop R)).and (ht.eventually (eventually_gt_atTop (μ Set.univ).toReal))).exists
  have hu : ball p r = Set.univ := Set.eq_univ_of_univ_subset (hR.trans (ball_subset_ball hRr))
  exact hbig.not_ge (hu ▸ h r hr)

/-- In positive complex dimension noncompactness follows from maximal volume growth. -/
theorem MaximalVolumeGrowth.noncompact (hvol : MaximalVolumeGrowth μ n) (hn : 0 < n) :
    NoncompactSpace X := by
  apply not_compactSpace_iff.mp
  intro hc
  exact hvol.unbounded hn isCompact_univ.isBounded

namespace CheegerColding

/-- Existence of the radial limit, including the collapsed case. -/
theorem BishopGromov.exists_limit (bg : BishopGromov μ n p) :
    ∃ c : ℝ, Tendsto (volumeRatio μ n p) atTop (𝓝 c) := by
  let f := fun r : ℝ => volumeRatio μ n p (max 1 r)
  have hpos (r : ℝ) : 0 < max 1 r := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hanti : Antitone f := fun a b hab =>
    bg (hpos a) (hpos b) (max_le_max le_rfl hab)
  have hbd : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨r,rfl⟩
    exact volumeRatio_nonneg _ _ _ (hpos r)
  refine ⟨_,(tendsto_atTop_ciInf hanti hbd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  simp only [f,max_eq_right hr]

/-- A limit at a single center bounds every ball from below with no loss.
Use an enlargement of factor `1 + dist p q / R`, tending to one. -/
theorem volumeRatio_lower_of_limit
    (bg : ∀ q, BishopGromov μ n q)
    (hf : ∀ q r, 0 < r → μ (ball q r) ≠ ⊤)
    (ht : Tendsto (volumeRatio μ n p) atTop (𝓝 c))
    (q : X) (r : ℝ) (hr : 0 < r) :
    c ≤ volumeRatio μ n q r := by
  let b := fun R : ℝ => 1 + dist p q / R
  have hb : Tendsto b atTop (𝓝 1) := by
    simpa only [id_eq,add_zero] using
      (tendsto_id.const_div_atTop (dist p q)).const_add (1:ℝ)
  have hlim : Tendsto (fun R => b R^(2*n) * volumeRatio μ n q r)
      atTop (𝓝 (volumeRatio μ n q r)) := by
    simpa only [one_pow,one_mul] using ((hb.pow (2*n)).mul_const (volumeRatio μ n q r))
  apply le_of_tendsto_of_tendsto ht hlim
  filter_upwards [eventually_ge_atTop r] with R hR
  have hR' := hr.trans_le hR
  have hb' : 0 < b R := by unfold b; positivity
  have he : R + dist p q = b R * R := by
    rw [show b R = 1 + dist p q / R from rfl,add_mul,one_mul,div_mul_cancel₀ _ hR'.ne']
  refine (volumeRatio_le_of_center_shift hR' hb' (hf q _ (mul_pos hb' hR')) he.le).trans ?_
  exact mul_le_mul_of_nonneg_left
    (bg q hr (mul_pos hb' hR') (he ▸ hR.trans (le_add_of_nonneg_right dist_nonneg)))
    (pow_nonneg hb'.le _)

/-- Changing the center by a sublinear distance preserves the asymptotic
volume ratio. The lower bound applies even to unrestricted moving centers. -/
theorem volumeRatio_tendsto_of_sublinear_shift
    {ι : Type*} {l : Filter ι} {R : ι → ℝ} {q : ι → X}
    (bg : ∀ z, BishopGromov μ n z)
    (hf : ∀ z r, 0 < r → μ (ball z r) ≠ ⊤)
    (ht : Tendsto (volumeRatio μ n p) atTop (𝓝 c))
    (hR : Tendsto R l atTop)
    (hq : Tendsto (fun i => dist (q i) p / R i) l (𝓝 0)) :
    Tendsto (fun i => volumeRatio μ n (q i) (R i)) l (𝓝 c) := by
  let b := fun i => 1 + dist (q i) p / R i
  have hb : Tendsto b l (𝓝 1) := by
    simpa only [add_zero] using hq.const_add (1:ℝ)
  have hR' : Tendsto (fun i => R i + dist (q i) p) l atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right dist_nonneg) hR
  have hu : Tendsto (fun i => b i^(2*n) * volumeRatio μ n p (R i + dist (q i) p))
      l (𝓝 c) := by
    simpa only [one_pow,one_mul,Function.comp_def] using (hb.pow (2*n)).mul (ht.comp hR')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hR.eventually (eventually_gt_atTop 0)] with i hi
    exact volumeRatio_lower_of_limit bg hf ht _ _ hi
  · filter_upwards [hR.eventually (eventually_gt_atTop 0)] with i hi
    have hb' : 0 < b i := by unfold b; positivity
    have he : R i + dist (q i) p = b i * R i := by
      rw [show b i = 1 + dist (q i) p / R i from rfl,add_mul,one_mul,div_mul_cancel₀ _ hi.ne']
    rw [he]
    exact volumeRatio_le_of_center_shift hi hb' (hf p _ (mul_pos hb' hi)) he.le

end CheegerColding
end MetricMeasure

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- In Liu's setting a single sharp constant works for all centers and radii. -/
theorem asymptotic_volume_ratio
    (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hvol : MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : X, Tendsto (volumeRatio g.volumeMeasure n q) atTop (𝓝 c) ∧
      ∀ r : ℝ, 0 < r → c * r^(2*n) ≤ (g.volumeMeasure (ball q r)).toReal := by
  have hf := volume_ball_ne_top hc hd
  have bg := (measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd
    (K.ricci_nonneg hb)).bishopGromov hf
  obtain ⟨p,a,ha,hl⟩ := hvol
  obtain ⟨c,ht⟩ := (bg p).exists_limit
  have hac : a ≤ c := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (le_div_iff₀ (pow_pos hr _)).mpr (hl r hr)
  refine ⟨c,ha.trans_le hac,fun q => ⟨?_,fun r hr => ?_⟩⟩
  · exact volumeRatio_tendsto_of_sublinear_shift (R := id) (q := fun _ => q) bg hf ht
      tendsto_id (tendsto_id.const_div_atTop (dist q p))
  · exact (le_div_iff₀ (pow_pos hr _)).mp (volumeRatio_lower_of_limit bg hf ht q r hr)

/-- The large-radius limit formulation is equivalent to the all-radii
hypothesis of the dimension theorem. The center here is arbitrary. -/
theorem maximalVolumeGrowth_iff_positive_limit
    (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (q : X) :
    MaximalVolumeGrowth g.volumeMeasure n ↔
      ∃ c : ℝ, 0 < c ∧ Tendsto (volumeRatio g.volumeMeasure n q) atTop (𝓝 c) := by
  constructor
  · intro hvol
    obtain ⟨c,hc',h⟩ := K.asymptotic_volume_ratio hdim hc hd hb hvol
    exact ⟨c,hc',(h q).1⟩
  · rintro ⟨c,hc',ht⟩
    have hf := volume_ball_ne_top hc hd
    have bg := (measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd
      (K.ricci_nonneg hb)).bishopGromov hf
    exact ⟨q,c,hc',fun r hr => (le_div_iff₀ (pow_pos hr _)).mp
      (volumeRatio_lower_of_limit bg hf ht q r hr)⟩

end Liu.ParallelComplexStructure
end KahlerRigidity

