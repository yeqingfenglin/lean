import KahlerRigidity.ContactTrace
import KahlerRigidity.ExtremalRays

/-!
# A directional Bochner identity at sharp contact

The product of the squared norm of the gradient with the radial weight
is one on the contact set. Its complex trace is a sum of a square and
a holomorphic sectional curvature term.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

variable {x : X}

theorem planeTrace_gradient_sq {V : (y : X) → TangentSpace (𝓡 n) y} (hV : SmoothField V x)
    (ha : ∀ᶠ y in 𝓝 x, ∀ a, K.J y (D.connection V y (K.J y a)) = D.connection V y a) :
    K.planeTrace (fun y => g.inner y (V y) (V y)) x (V x) =
      4 * g.inner x (D.connection V x (V x)) (D.connection V x (V x)) +
      2 * D.curvatureTensor x (V x) (K.J x (V x)) (V x) (K.J x (V x)) := by
  have h₁ := K.ddField_anti_trace hV hV ha
  have h₂ := K.isometry x (D.connection V x (K.J x (V x))) (D.connection V x (K.J x (V x)))
  rw [ha.self_of_nhds] at h₂
  have h₃ := congrArg (fun u : TX x => g.inner x u (V x)) h₁
  simp only [map_add, add_apply] at h₃
  change D.hessian _ x (V x) (V x) +
    D.hessian _ x (K.rotate V x) (K.rotate V x) = _
  rw [hessian_field_sq D hV hV, hessian_field_sq D (K.rotate_reg hV) hV,
    LeviCivitaData.curvatureTensor, K.curvature_J]
  change g.inner x (D.connection V x (V x)) (D.connection V x (V x)) =
    g.inner x (D.connection V x (K.rotate V x)) (D.connection V x (K.rotate V x)) at h₂
  linarith only [h₂,h₃]

variable [T2Space X]

theorem weighted_gradient_trace {F : X → ℝ}
    (hr : SmoothGerm n F x)
    (ht : ∀ᶠ y in 𝓝 x, ∀ a, K.planeTrace F y a = 0) :
    let U := D.gradient F
    let s := g.inner x (U x) (U x)
    let A := D.connection U x (U x) + s • U x
    K.planeTrace (fun y => radialWeight (F y) * g.inner y (U y) (U y)) x (U x) =
      radialWeight (F x) * (4 * g.inner x A A +
        2 * D.curvatureTensor x (U x) (K.J x (U x)) (U x) (K.J x (U x))) := by
  intro U s A
  have hV := gradient_reg D hr
  have ha : ∀ᶠ y in 𝓝 x, ∀ a, K.J y (D.connection U y (K.J y a)) = D.connection U y a := by
    filter_upwards [ht, Filter.Eventually.eventually_nhds hr] with y hy h'y
    exact K.gradient_anti h'y hy
  dsimp only [U,A,s]
  rw [K.weighted_trace hr ht.self_of_nhds (inner_reg g hV hV),
    K.planeTrace_gradient_sq hV ha, inner_derivative D hV hV]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  ring

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "TX" => TangentSpace (𝓡 n)

variable {K} {p x : X} {F : X → ℝ}

omit [ConnectedSpace X] in
theorem LogContact.radius (h : K.LogContact p F x) :
    radialWeight (F x) = dist p x ^ 2 := by
  rw [h.touch, radialWeight, two_mul, Real.exp_add, Real.exp_log (dist_pos.mpr h.off), pow_two]

theorem LogContact.unit_gradient (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) :
    radialWeight (F x) * g.inner x (D.gradient F x) (D.gradient F x) = 1 := by
  have hsec := K.radialParallelNonneg_iff.mpr (fun y v _ => K.sectional_nonneg hb y v)
  rw [h.radius, h.norm hc hd hsec, mul_inv_cancel₀ (pow_ne_zero 2 (dist_ne_zero.mpr h.off))]

/-- The logarithmic gradient has zero holomorphic sectional curvature and
its radial covariant derivative is completely determined. -/
theorem LogContact.gradient_eq (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) :
    let U := D.gradient F
    let s := g.inner x (U x) (U x)
    D.curvatureTensor x (U x) (K.J x (U x)) (U x) (K.J x (U x)) = 0 ∧
      D.connection U x (U x) = (-s) • U x := by
  intro U s
  let A := D.connection U x (U x) + s • U x
  have hU := gradient_reg D h.reg
  have hw := h.reg.comp weight_smooth
  have hm : ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) →
      radialWeight (F y) * g.inner y (U y) (U y) ≤
        radialWeight (F x) * g.inner x (U x) (U x) := by
    filter_upwards [h.nearby] with y hy
    intro he
    exact ((hy he).unit_gradient hc hd hb).trans_le (h.unit_gradient hc hd hb).ge
  have hsec := K.radialParallelNonneg_iff.mpr (fun y v _ => K.sectional_nonneg hb y v)
  have hle := h.max hc hd hsec (φ := fun y => radialWeight (F y) * g.inner y (U y) (U y))
    (hw.mul (inner_reg g hU hU)) hm
  unfold U at hle
  rw [K.weighted_gradient_trace h.reg h.trace] at hle
  have h₀ : 4 * g.inner x A A +
      2 * D.curvatureTensor x (U x) (K.J x (U x)) (U x) (K.J x (U x)) ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (weight_pos _)
  have hA : A = 0 := by
    by_contra hn
    linarith only [h₀, g.pos x A hn, hb x (U x) (U x)]
  constructor
  · rw [hA, map_zero] at h₀
    linarith only [h₀, hb x (U x) (U x)]
  · rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hA

theorem LogContact.derivative_J (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) :
    let U := D.gradient F
    D.connection U x (K.J x (U x)) = g.inner x (U x) (U x) • K.J x (U x) := by
  intro U
  have hg := congrArg (K.J x) (K.gradient_anti h.reg h.trace.self_of_nhds (U x))
  rw [K.sq, (h.gradient_eq hc hd hb).2, map_smul, neg_smul] at hg
  exact neg_injective hg

end KahlerRigidity.Liu.ParallelComplexStructure
