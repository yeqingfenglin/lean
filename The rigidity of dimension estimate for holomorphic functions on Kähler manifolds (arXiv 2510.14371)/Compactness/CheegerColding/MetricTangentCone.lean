import CheegerColding.PowerRays
import CheegerColding.ConeLink
import CheegerColding.RadialCosine

/-!
# Volume cone rigidity and metric tangent cones

A weighted power law suffices for the first assertion. At a point of
positive ordinary density a diagonal family of rescaled smooth
manifolds realizes the same law at the specified tangent vertex.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k w : ℕ → ℝ} {c R r : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}

theorem PointedLimit.volume_cone_rigidity (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ u : ℝ, 0 < u → Tendsto (fun i => w i * (M i).volume.real (ball (p i) u))
      atTop (𝓝 (c*u^(m+1)))) : RadialCone o :=
  ⟨L.radial_cosine hm M hk hw hc hv,fun _ hx => L.power_ray M hk hw hc hv hx⟩

theorem PointedLimit.metric_cone (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ u : ℝ, 0 < u → Tendsto (fun i => w i * (M i).volume.real (ball (p i) u))
      atTop (𝓝 (c*u^(m+1)))) : IsMetricCone o :=
  (L.volume_cone_rigidity hm M hk hw hc hv).metric_cone

variable {K : ℝ} {T : Type*} [MetricSpace T] [ProperSpace T] {v : T} {z : Y}
    (L : PointedLimit o X p) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1))

include L M hk ha hnc

theorem TangentAt.radial_cone (hm : 0 < m) (A : TangentAt z v) : RadialCone v := by
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨φ,μ,hφ,⟨H⟩,hreg,hcomp,h₁,_,hu⟩ := L.raw_volume M hk
  let _ := hreg
  let _ := (h₁ _ ha hnc).2
  obtain ⟨θ,hθ,_,ht,_⟩ := hcomp.density (by omega) z (fun r hr => (hu z r hr).1)
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,⟨P⟩,hvol⟩ :=
    A.smooth_volume (fun i => M (φ i)) (fun i => hk _) H ht
  apply P.volume_cone_rigidity hm N hκ (w := fun _ => 1) (fun _ => zero_lt_one)
    (mul_pos hθ.1 (euclideanUnitBallVolume_pos (m+1)))
  intro R hR
  simpa only [one_mul,mul_assoc] using hvol R hR

/-- Every proper tangent at every point of a noncollapsed limit is a
pointed Euclidean metric cone over a compact link of diameter at most π. -/
theorem TangentAt.metric_cone (hm : 0 < m) (A : TangentAt z v) : IsMetricCone v :=
  (A.radial_cone L M hk ha hnc hm).metric_cone

end CheegerColding