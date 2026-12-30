import Applications.ConeFrameComplexBasic

/-!
# Uniform bounds for the approximate complex coordinates

On the full ball both components are bounded at the radius scale.
The mean squared antiholomorphic error is independent of the radius
and of the size of the frame.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



open UniformWeight GradientEstimate

private theorem quadratic_bound (hu : Sharp K q R δ u)
    (hδ : δ ≤ 1) {x : X} (hx : x ∈ ball q R) :
    energy D u x ≤ 4*R^2 := by
  have hr := (mem_ball.mp hx).le
  rw [dist_comm] at hr
  have ha := (abs_le.mp (hu.value x hx)).2
  have hn := pow_le_pow_left₀ dist_nonneg hr 2
  unfold energy
  nlinarith [hu.gradient x hx,mul_le_mul_of_nonneg_right hδ (sq_nonneg R)]

theorem Frame.coordinate_dbar_mean (h : Frame D q R δ b) (hu : Sharp K q R δ u)
    (hR : 0 < R) (hδ : δ ≤ 1) (i : Fin k) :
    let F := frameCoordinate K q u (b i)
    let W := dbar K (fun y => (F y).re) (fun y => (F y).im)
    MeanBound g.volumeMeasure (ball q R)
      (fun x => g.inner x (W x) (W x)) (16*δ) := by
  intro F W
  obtain ⟨ha,hb⟩ := frameCoordinate_smooth K q hu.smooth (h.smooth i)
  have hW := dbar_smooth K ha hb
  have hc : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (fun y => g.inner y (W y) (W y)) := fun x =>
    (inner_reg g (Eventually.of_forall hW) (Eventually.of_forall hW) (x := x)).self_of_nhds
  have hbnd (x : X) (hx : x ∈ ball q R) : g.inner x (W x) (W x) ≤
      8*hessianError D u x + 8*R^2*hessianSq D (b i) x := by
    have hB : energy D (b i) x ≤ 4 := by
      rw [← gradNorm_sq]
      exact (pow_le_pow_left₀ (show 0 ≤ g.tangentNorm x (D.gradient (b i) x) from
        Real.sqrt_nonneg _) (h.gradient i x hx) 2).trans_eq (by norm_num)
    have hU := quadratic_bound K hu hδ hx
    refine (frameCoordinate_dbar_bound K q hu.smooth (h.smooth i) x).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (hessianError_nonneg D u x))
      (mul_le_mul_of_nonneg_right (by linarith) (hessianSq_nonneg D (b i) x))
  have hs := (hu.hessianMean.mul (by norm_num : (0:ℝ) ≤ 8)).add
    ((h.hessianMean i).mul (by positivity : (0:ℝ) ≤ 8*R^2))
  apply (hs.mono measurableSet_ball _ hbnd).weaken
  · apply le_of_eq
    rw [show 8*R^2 * (δ/R^2) = 8*δ by field_simp]
    ring
  refine hs.integrable.mono' hc.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g.inner x (W x) (W x)
    from real_inner_self_nonneg (x := W x))]
  exact hbnd x hx

variable [ConnectedSpace X]

theorem Frame.coordinate_bound (h : Frame D q R δ b) (hu : Sharp K q R δ u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hδ : δ ≤ 1) (i : Fin k) {x : X} (hx : x ∈ ball q R) :
    |(frameCoordinate K q u (b i) x).re| ≤ 2*R ∧
    |(frameCoordinate K q u (b i) x).im| ≤ 4*R := by
  have hr := mem_ball.mp hx
  rw [dist_comm] at hr
  have hR := dist_nonneg.trans_lt hr
  constructor
  · change |b i x - b i q| ≤ _
    rw [abs_sub_comm]
    exact (h.difference hc hd i q x (by simpa using hr)).trans (by linarith)
  · let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
    have h₁ : ‖K.J x (D.gradient (b i) x)‖ ≤ 2 := by
      change g.tangentNorm x (K.J x (D.gradient (b i) x)) ≤ 2
      rw [RiemannianMetric.tangentNorm,K.isometry]
      exact h.gradient i x hx
    have h₂ : ‖D.gradient u x‖ ≤ 2*R := by
      change g.tangentNorm x (D.gradient u x) ≤ 2*R
      exact Real.sqrt_le_iff.mpr ⟨by positivity,(quadratic_bound K hu hδ hx).trans_eq (by ring)⟩
    exact (abs_real_inner_le_norm (K.J x (D.gradient (b i) x)) (D.gradient u x)).trans
      ((mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)).trans_eq (by ring))

end CheegerColding.ConePotential
