import CheegerColding.PointedLimit
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Filter.Finite

/-!
# Compactness and sampled Lipschitz maps

Finite nets in a single approximating ball yield total boundedness of
bounded subsets of the limit. Nets inside a compact limit set then
upgrade convergence of sampled Lipschitz functions to uniform convergence.
-/

noncomputable section
set_option autoImplicit false

namespace CheegerColding.PointedLimit

open Filter Metric Set
open scoped Topology

variable {Y : Type*} [MetricSpace Y] {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} (L : PointedLimit o X p)

include L in
/-- Every bounded subset of a pointed limit of proper spaces is totally
bounded. Completeness of the limit is not needed here. -/
theorem totallyBounded_of_isBounded [∀ i, ProperSpace (X i)] {S : Set Y}
    (hS : Bornology.IsBounded S) : TotallyBounded S := by
  obtain ⟨R, hR, hsub⟩ := hS.subset_closedBall_lt 0 o
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hδ : 0 < ε/2 := half_pos hε
  obtain ⟨i, hd⟩ := (L.distortion R hR _ hδ).exists
  have him : L.sample i '' S ⊆ closedBall (p i) (R+ε/2) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := (abs_le.mp (hd _ (hsub hx) o (mem_closedBall_self hR.le))).2
    rw [L.base] at h
    exact mem_closedBall.mpr (by linarith only [h, mem_closedBall.mp (hsub hx)])
  have hb := (isCompact_closedBall _ _).totallyBounded.subset him
  obtain ⟨T, hT, hfin, hnet⟩ := Metric.finite_approx_of_totallyBounded hb _ hδ
  let : Nonempty Y := ⟨o⟩
  choose! g hg hfg using fun z (hz : z ∈ T) => hT hz
  refine ⟨g '' T, hfin.image g, ?_⟩
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hnet (mem_image_of_mem _ hx))
  have h := (abs_le.mp (hd _ (hsub hx) _ (hsub (hg z hz)))).1
  rw [hfg z hz] at h
  exact mem_iUnion₂.mpr ⟨g z, mem_image_of_mem g hz,
    mem_ball.mpr (by linarith only [h, mem_ball.mp hxz])⟩

include L in
/-- A complete pointed limit of proper spaces is proper. -/
theorem proper_of_complete [CompleteSpace Y] [∀ i, ProperSpace (X i)] : ProperSpace Y := by
  constructor
  intro x r
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨L.totallyBounded_of_isBounded isBounded_closedBall, isClosed_closedBall.isComplete⟩

variable {Z : Type*} [PseudoMetricSpace Z] {B : ∀ i, X i → Z} {b : Y → Z}

/-- A pointwise limit along the samples retains the Lipschitz constant. -/
theorem lipschitz_limit (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y))) :
    LipschitzWith 1 b := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  apply le_of_tendsto_of_tendsto ((hb x).dist (hb y)) (L.dist_tendsto x y)
  refine Eventually.of_forall fun i => ?_
  simpa only [NNReal.coe_one, one_mul] using
    (hB i).dist_le_mul (L.sample i x) (L.sample i y)

/-- No continuity of the individual sampling maps is required. -/
theorem uniform_on_compact (hB : ∀ i, LipschitzWith 1 (B i))
    (hb : ∀ y, Tendsto (fun i => B i (L.sample i y)) atTop (𝓝 (b y)))
    {K : Set Y} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i y => B i (L.sample i y)) b atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε/4 := by linarith
  obtain ⟨R, hR, hsub⟩ := hK.isBounded.subset_closedBall_lt 0 o
  obtain ⟨T, hT, hfin, hnet⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded _ hδ
  have he : ∀ᶠ i in atTop, ∀ z ∈ T, dist (b z) (B i (L.sample i z)) < ε/4 := by
    refine (Filter.eventually_all_finite hfin).mpr fun z _ => ?_
    filter_upwards [Metric.tendsto_nhds.mp (hb z) _ hδ] with i hi
    rwa [dist_comm]
  filter_upwards [L.distortion R hR _ hδ, he] with i hd hi
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hnet hx)
  have h₁ := (L.lipschitz_limit hB hb).dist_le_mul x z
  have h₂ := (hB i).dist_le_mul (L.sample i z) (L.sample i x)
  rw [NNReal.coe_one, one_mul] at h₁ h₂
  have h₃ := (abs_le.mp (hd _ (hsub (hT hz)) _ (hsub hx))).2
  rw [dist_comm z x] at h₃
  exact (dist_triangle4 _ (b z) (B i (L.sample i z)) _).trans_lt
    (by linarith only [mem_ball.mp hxz, h₁, h₂, h₃, hi z hz])

end CheegerColding.PointedLimit
