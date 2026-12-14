import KahlerRigidity.CheegerColding.StableLimit
import KahlerRigidity.CheegerColding.LimitImage
import KahlerRigidity.CheegerColding.ThickImage
import KahlerRigidity.CheegerColding.ImageControl
import KahlerRigidity.CheegerColding.ImageVolume

/-!
# Maximal growth from a Euclidean model

The lower volume bound is derived in the full-dimensional case by
holomorphic mapping. Uniform control of the holomorphic functions and
their gradients supplies a scale-independent Lipschitz bound. The
target contains a fixed complex ball, hence the original volume ratio
cannot tend to zero. This argument uses no volume convergence theorem
for full-dimensional limits.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- Under the dimension threshold a sequence with a full-dimensional
Euclidean limit cannot have a vanishing unnormalized volume ratio. -/
theorem full_limit_noncollapse
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : Flat (2*n)))
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ¬ Collapsing B g.volumeMeasure n := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  have hmc := measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd (K.ricci_nonneg hb)
  have hf := volume_ball_ne_top hc hd
  have hw := B.weakVolume_of_contraction hmc hf (volume_ball_pos (g := g))
  obtain ⟨φ,x,R,δ,a,f,hφ,hR,hδ,hf',hn,hsep⟩ :=
    B.separating_family hg ht hf hw (K.mean_stable ha hm hdim hc hd hb B p (2*d)) hsize
  let L := 2 + ‖x‖ + R
  have hL : 1 ≤ L := by unfold L; linarith [norm_nonneg x]
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨C,hC,hcontrol⟩ := image_control hg ht p n d L δ hL hδ
  obtain ⟨c,hc',hlower⟩ := complex_image_volume_lower hdim hc hd hL' hC hδ
  intro hzero
  unfold Collapsing at hzero
  obtain ⟨i,⟨hi,hs⟩,hbound,hsmall⟩ := (hsep.and ((hφ.tendsto_atTop.eventually
    (B.bounds x)).and ((hzero.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hc')))).exists
  let q := B.center (φ i)
  let z := B.sample (φ i) x
  let r := B.scale (φ i)
  have hr : 0 < r := B.pos _
  have hdist : r*R + dist z q ≤ r*L := by
    have hle : dist q z ≤ r*(2+‖x‖) := hbound
    rw [dist_comm z q]
    unfold L
    rw [mul_add,add_comm]
    exact add_le_add hle le_rfl
  obtain ⟨F,hF,hclose,hcover⟩ := thick_image ht (fun y => smooth_control hd y (ha y).1)
    hsize (hf' i) (mul_pos hr hR) (mul_pos hr hL') hδ (closedBall_subset_closedBall' hdist)
    hi hs
  have hbase : ∀ y ∈ closedBall q r, dist (F y) (f i y) ≤ δ := fun y hy =>
    hclose y (closedBall_subset_closedBall (le_mul_of_one_le_right hr.le hL) hy)
  have hlip := hcontrol q r hr (f i) F (hf' i) hF (hn i) hbase
  have hv := hlower q r hr F a hlip
    (hcover.trans (Set.image_mono (ball_subset_ball' hdist)))
  have hbg : volumeRatio g.volumeMeasure n q (r*L) ≤ volumeRatio g.volumeMeasure n q r :=
    hmc.bishopGromov hf q hr (mul_pos hr hL') (le_mul_of_one_le_right hr.le hL)
  exact (hv.trans hbg).not_gt hsmall

/-- A single Euclidean model at infinity, with no dimension bound or
volume condition imposed on it, suffices. -/
theorem volume_growth_of_euclidean_model
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (he : ∃ k : ℕ, MovingLimit p (0 : Flat k))
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  have hmc := measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd (K.ricci_nonneg hb)
  have hf := volume_ball_ne_top hc hd
  have bg := hmc.bishopGromov hf
  obtain ⟨k,hk⟩ := he
  by_contra hneg
  obtain ⟨B,hzero⟩ := hk.collapsed (bg _) (hf _) hneg
  rcases (B.dimension_le bg hf (volume_ball_pos (g := g))).eq_or_lt with heq|hlt
  · subst k
    exact K.full_limit_noncollapse ha hm hdim hc hd hb B hsize hzero
  · have hle := K.euclidean_dimension ha hm hdim hc hd hb B p d
    have hh : N₁ (k / 2) d ≤ N₃ n d := Nat.choose_le_choose _ (by omega)
    exact Nat.not_succ_le_self _ (hsize.trans (hle.trans hh))

/-- The growth conclusion with only one residual metric input. -/
theorem volume_growth_of_line_splitting
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hmodel : HasRegularPointAtInfinity p ∨ SplitsResidualLines p)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  have hmc := measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd (K.ricci_nonneg hb)
  have hf := volume_ball_ne_top hc hd
  have bg := hmc.bishopGromov hf
  apply K.volume_growth_of_euclidean_model ha hm hdim hc hd hb _ hsize
  rcases hmodel with hr|hs
  · exact euclidean_of_regular_point p bg hf (volume_ball_pos (g := g)) hr
  · exact euclidean_of_splitting p bg hf (volume_ball_pos (g := g))
      (hasSegments_of_complete hc hd) hs

end KahlerRigidity.Liu.ParallelComplexStructure
