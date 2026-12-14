import KahlerRigidity.LiuDistance
import KahlerRigidity.LiuContact
import KahlerRigidity.LiuCoordinates
import KahlerRigidity.LiuMaximumModulus
import Mathlib.Analysis.Convex.Slope

/-!
# Gang Liu's three-circle theorem

The intrinsic distance is the metric in the growth spaces. The input is a
smooth complete Riemannian metric with parallel orthogonal complex structure,
a compatible complex atlas, and nonnegative holomorphic sectional curvature.
No lower bound for arbitrary real sectional curvatures is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Real PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- The local strict maximum test includes points in the cut locus. -/
theorem strictTestOn (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    {f : X → ℂ} {Ω : Set X} (hΩ : IsOpen Ω)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ f Ω)
    (hl : ∀ x ∈ Ω, ∀ w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w)
    (p : X) : StrictTestOn p f Ω := by
  intro x hxΩ b ε hn hb he hx
  have hpx := dist_pos.mp (he.trans hx)
  obtain ⟨U,ρ,V,hU,hxU,hρ,hval,hmajor,hneg⟩ :=
    log_distance_support K (K.radialParallelNonneg_iff.mpr hsec) hc p x hpx he
      (hx.trans_eq (hd p x))
  refine K.no_shifted_max_on hΩ hf hl hxΩ hn hb hx hU hxU hρ ?_ ?_ hneg
  · rw [hd, hval]
  · intro y hy
    rw [hd]
    exact hmajor y hy

theorem strictTest (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    {f : X → ℂ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hl : ∀ x w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w)
    (p : X) : StrictTest p f :=
  fun x => K.strictTestOn hc hd hsec isOpen_univ hf.contMDiffOn
    (fun y _ => hl y) p x (Set.mem_univ x)

variable [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]

/-- The local three-circle theorem for a holomorphic function on an open ball.
Only the values inside the ball are used, including the witness of nonvanishing.
This form also applies on compact manifolds. -/
theorem threeCircle_log_on (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) {f : X → ℂ} {T : ℝ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) f (Metric.ball p T))
    (hn : ∃ x ∈ Metric.ball p T, f x ≠ 0)
    {r s R : ℝ} (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R) (hrR : r < R) (hRT : R < T) :
    log (maxModulus p f s) ≤
      ((log R - log s) * log (maxModulus p f r) +
      (log s - log r) * log (maxModulus p f R)) / (log R - log r) := by
  let : ProperSpace X := proper_of_complete hc hd
  obtain ⟨hu,hl⟩ := K.smooth_and_linear_on ha Metric.isOpen_ball hf
  have ht := K.strictTestOn hc hd hsec Metric.isOpen_ball hu hl p
  have hcomp {t : ℝ} (h : t < T) : IncreasingComparison p f t :=
    annulus_pos_on Metric.isOpen_ball (Metric.closedBall_subset_ball h) hf.continuousOn ht
  have hcont {t : ℝ} (h : t < T) : ContinuousOn f (Metric.closedBall p t) :=
    hf.continuousOn.mono (Metric.closedBall_subset_ball h)
  obtain ⟨x,hx,hnx⟩ := hn
  rw [Metric.mem_ball, dist_comm] at hx
  obtain ⟨t,hlo,hhi⟩ := exists_between (max_lt hRT hx)
  obtain ⟨hRt,hxt⟩ := max_lt_iff.mp hlo
  have hp := maxModulus_pos_on (hcomp hhi) (hcont hhi) ⟨x,hxt,hnx⟩ hr (hrR.trans hRt).le
  exact log_maxModulus_on (hcomp hRT) (hcont hRT) hp hr hs hS hrR

/-- Convexity in the logarithmic radius throughout the open ball. -/
theorem threeCircle_convexOn (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) {f : X → ℂ} {T : ℝ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) f (Metric.ball p T))
    (hn : ∃ x ∈ Metric.ball p T, f x ≠ 0) :
    ConvexOn ℝ (Set.Iio (log T)) (fun t => log (maxModulus p f (exp t))) := by
  refine convexOn_of_slope_mono_adjacent (convex_Iio _) ?_
  intro x y z _ hz hxy hyz
  have hT : 0 < T := by
    obtain ⟨w,hw,_⟩ := hn
    exact dist_nonneg.trans_lt (Metric.mem_ball.mp hw)
  have h := K.threeCircle_log_on ha hc hd hsec p hf hn (exp_pos x)
    (exp_le_exp.mpr hxy.le) (exp_le_exp.mpr hyz.le) (exp_lt_exp.mpr (hxy.trans hyz))
    ((exp_lt_exp.mpr (show z < log T from hz)).trans_eq (exp_log hT))
  simp only [log_exp] at h
  rw [le_div_iff₀ (sub_pos.mpr (hxy.trans hyz))] at h
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  linarith only [h]

variable [NoncompactSpace X]

/-- The annular form, for all centers, all positive radii and all real slopes. -/
theorem threeCircle (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) : ThreeCircle p (holomorphicAlgebra d) := by
  let : ProperSpace X := proper_of_complete hc hd
  apply threeCircle_of_strict
  intro f hf
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  exact K.strictTest hc hd hsec hs hl p

/-- The logarithm of the maximum modulus is convex in log radius.
The zero function is excluded because its logarithm is undefined. -/
theorem threeCircle_log (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) {f : X → ℂ} (hf : MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) f)
    (hn : f ≠ 0) {r s R : ℝ} (hr : 0 < r) (hs : r ≤ s) (hS : s ≤ R) (hrR : r < R) :
    log (maxModulus p f s) ≤
      ((log R - log s) * log (maxModulus p f r) +
      (log s - log r) * log (maxModulus p f R)) / (log R - log r) := by
  let : ProperSpace X := proper_of_complete hc hd
  exact log_maxModulus (K.threeCircle ha hc hd hsec p) hf hf.continuous hn hr hs hS hrR

/-- Theorem 2.4 for the Taylor maps in a centered complex chart. -/
theorem orderBound (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) : OrderBound p (K.coordinates ha hd p).taylor :=
  (K.coordinates ha hd p).orderBound (K.threeCircle ha hc hd hsec p)

/-- Finite dimensionality follows from the injective Taylor jet map,
without a Ricci curvature or volume hypothesis. -/
theorem finite_O (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) (j : ℕ) : FiniteDimensional ℂ (O d p j) := by
  let : Finite {b : Fin d →₀ ℕ // weight b ≤ j} :=
    (Finsupp.finite_of_degree_le (σ := Fin d) j).to_subtype
  let := Fintype.ofFinite {b : Fin d →₀ ℕ // weight b ≤ j}
  exact Module.Finite.of_injective ((K.coordinates ha hd p).jet j)
    ((K.coordinates ha hd p).jet_injective (K.threeCircle ha hc hd hsec p) j)

/-- The sharp upper dimension bound with no splitting or volume hypothesis. -/
theorem dimension_le (ha : K.AtlasCompatible d) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hsec : ∀ x (u : TangentSpace (𝓡 n) x), u ≠ 0 → 0 ≤ D.sectionalCurvature x u (K.J x u))
    (p : X) (j : ℕ) : Module.finrank ℂ (O d p j) ≤ N₁ d j := by
  simpa only [O, Fintype.card_fin] using
    (K.coordinates ha hd p).dimension_le (K.threeCircle ha hc hd hsec p) j

end KahlerRigidity.Liu.ParallelComplexStructure
