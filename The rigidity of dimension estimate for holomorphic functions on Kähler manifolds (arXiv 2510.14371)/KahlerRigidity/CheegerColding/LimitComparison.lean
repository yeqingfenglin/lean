import KahlerRigidity.LiuApplications
import KahlerRigidity.CheegerColding.RicciTransport
import KahlerRigidity.CheegerColding.QuadraticLimit
import KahlerRigidity.CheegerColding.DistanceBarrier
import KahlerRigidity.CheegerColding.ContractionIntegral

/-!
# Scalar projections of holomorphic limits satisfy quadratic comparison

The radial comparison uses the Ricci inequality for the same metric as
the gradient estimate. Each real linear projection of a holomorphic
function is the real part of a complex multiple.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure
open KahlerRigidity.CheegerColding

variable {m n k d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

private theorem real_projection (l : ℂ →L[ℝ] ℝ) :
    ∃ c : ℂ, ∀ z, l z = (c*z).re := by
  refine ⟨(l 1 : ℂ) - (l Complex.I : ℂ) * Complex.I,fun z => ?_⟩
  have h : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul]
  have he := congrArg l h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  rw [← he]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem distance_comparison (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (l : ℂ →L[ℝ] ℝ)
    {f : X → ℂ} (hf : f ∈ holomorphicAlgebra n) : DistanceComparison m (l ∘ f) := by
  obtain ⟨a,he⟩ := real_projection l
  have hmem : a • f ∈ holomorphicAlgebra n :=
    (holomorphicAlgebra n (X := X)).toSubmodule.smul_mem a hf
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hmem
  obtain ⟨hu,hv⟩ := smooth_parts hs
  have hΔ := K.laplacian_pair hu hv (K.isCR_of_mvfderiv hs hl)
  have hfun : (l ∘ f) = fun y => ((a • f) y).re := funext fun y => he _
  rw [hfun]
  intro ι _ p c b A r x hA hr hfar hpos hmax
  exact distance_barrier D hm hc hd (K.ricci_nonneg hb) hu (fun y => (hΔ y).1)
    (p := p) (c := c) (b := b) hA hr hfar hpos hmax

variable [NoncompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- All scalar projections obey the limiting comparison without an
assumption on the Laplacian in the moving coordinates. -/
theorem limit_quadratic (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) {p : X}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {f : ℕ → X → ℂ}
    (hg : ∀ i, f i ∈ growthSpace (holomorphicAlgebra n) p d)
    (hn : ∀ i y, dist (B.center (φ i)) y ≤ B.scale (φ i) → ‖f i y‖ ≤ 1)
    {F : EuclideanSpace ℝ (Fin k) → ℂ} (hF : Continuous F)
    (hu : TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z)) F atTop)
    (l : ℂ →L[ℝ] ℝ) : QuadraticComparison (l ∘ F) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have ht := measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd (K.ricci_nonneg hb)
  have hf := volume_ball_ne_top hc hd
  have hw := B.weakVolume_of_contraction ht hf (volume_ball_pos (g := g))
  let W := B.measuredData hf hw
  obtain ⟨hthree,hgrad⟩ := K.estimates ha hm hc hd hb
  have hcont (i) : Continuous (l ∘ f i) :=
    l.continuous.comp (MDifferentiable.continuous (hg i).1)
  refine BlowDown.quadratic_comparison (B := B) hφ hcont
    (fun i => K.distance_comparison ha hm hc hd hb l (hg i).1)
    ?_ (l.continuous.comp hF) (fun x => l.continuous.continuousAt.tendsto.comp
      ((tendstoLocallyUniformlyOn_univ.mpr hu).tendsto_at (Set.mem_univ x)))
  intro L hL ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp l.uniformContinuous ε hε
  filter_upwards [W.uniform_on_ball hgrad hthree hφ hg hn hu 0 L hL δ hδ] with i hi
  intro y hy
  exact hclose (hi y hy).2

end KahlerRigidity.Liu.ParallelComplexStructure
