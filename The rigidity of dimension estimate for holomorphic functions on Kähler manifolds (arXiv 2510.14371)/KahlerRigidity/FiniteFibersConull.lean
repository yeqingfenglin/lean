import KahlerRigidity.FiniteFibersIrreducible

/-!
# Full occupancy off a null set

Applying the dichotomy to the closure of graph evaluation removes the
local hypothesis that a branch is met. Over a conull set, every affine
point comes from a regular point of the manifold.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open TopologicalSpace MvPolynomial
open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)


namespace Equations

variable {B} (M : B.Equations)
local notation "Pₙ" => MvPolynomial (Fin n) ℂ

theorem attained_eq [ConnectedSpace X] {P : Pₙ} (hne : P ≠ 0)
    (h : B.SimpleCover P) (ho : IsOpen (M.attained P)) :
    M.attained P = B.affineProjection ⁻¹' principal P := by
  have hc := isClosed_closure (s := range M.affineMap)
  have hloc (a) (ha : eval (B.affineProjection a) P ≠ 0) :
      ∀ᶠ b in 𝓝 a, b ∈ closure (range M.affineMap) ↔ a ∈ closure (range M.affineMap) := by
    by_cases hx : a ∈ closure (range M.affineMap)
    · filter_upwards [ho.mem_nhds (show a ∈ M.attained P from ⟨hx,ha⟩)] with b hb
      exact iff_of_true hb.1 hx
    · filter_upwards [hc.isOpen_compl.mem_nhds hx] with b hb
      exact iff_of_false hb hx
  obtain ⟨x,hx,hp⟩ := dense_iff_inter_open.mp
    (dense_nonzero_polynomial (differentiable_of_coordinates B.coordinates) B.regular hne).2
    _ M.good_open M.good_dense.nonempty
  refine Subset.antisymm inter_subset_right fun a ha => ⟨?_,ha⟩
  exact (h.dichotomy _ hloc (M.affineMap ⟨x,hx⟩) a hp ha).mp
    (subset_closure (mem_range_self _))

theorem conull_principal [ConnectedSpace X] {P : Pₙ} (hne : P ≠ 0) (hocc : M.Occupies P) :
    ∃ Q : Pₙ, Q ≠ 0 ∧ B.SimpleCover Q ∧
      (∀ z, eval z Q ≠ 0 → eval z M.Q ≠ 0) ∧
      M.attained Q = B.affineProjection ⁻¹' principal Q ∧
      volume (B.affineProjection '' ((B.affineProjection ⁻¹' principal Q) \ range M.affineMap)) = 0 := by
  obtain ⟨R,hR,_,_,hcard,hbranch⟩ := M.holomorphic_covering
  let Q := R * P * B.divisor
  have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero hR hne) B.divisor_ne
  have hs (z) (hz : eval z Q ≠ 0) :
      eval z R ≠ 0 ∧ eval z P ≠ 0 ∧ eval z B.divisor ≠ 0 := by
    simpa [Q,map_mul,and_assoc] using hz
  have hcov : B.SimpleCover Q := by
    refine ⟨fun z hz => (hs z hz).2.2,fun z hz => (hcard z (hs z hz).1).2,?_⟩
    intro a ha
    obtain ⟨e,he,hp,_,hd⟩ := hbranch a (hs _ ha).1
    exact ⟨e,he,hp,hd⟩
  have hocc' : M.Occupies Q := by
    intro e he ht A ho hc hA h nz
    exact hocc e he ht A ho hc hA (fun z hz => (hs _ (h z hz)).2.1) nz
  obtain ⟨ho,hμ⟩ := M.attained_open hocc' (by
    intro a ha
    obtain ⟨e,he,hp,ht,_⟩ := hbranch a (hs _ ha).1
    exact ⟨e,he,hp,fun z hz => (hcard z (ht hz)).1⟩)
  have h := M.attained_eq hQ hcov ho
  rw [h] at hμ
  exact ⟨Q,hQ,hcov,fun z hz => (hcard z (hs z hz).1).1,h,hμ⟩

theorem conull_fibers [ConnectedSpace X] {P : Pₙ} (hne : P ≠ 0) (hocc : M.Occupies P) :
    ∀ᵐ z : E ∂volume, (B.affineProjection ⁻¹' {z}).Finite ∧
      (B.affineProjection ⁻¹' {z}).ncard = B.k ∧ B.affineProjection ⁻¹' {z} ⊆ range M.affineMap := by
  obtain ⟨Q,hQ,hcov,_,_,hμ⟩ := M.conull_principal hne hocc
  let T := B.affineProjection '' ((B.affineProjection ⁻¹' principal Q) \ range M.affineMap)
  have ht : ∀ᵐ z : E ∂volume, z ∉ T := by simpa only [ae_iff,not_not] using! hμ
  filter_upwards [ae_eval_ne_zero hQ,ht] with z hz ht'
  refine ⟨(hcov.card z hz).1,(hcov.card z hz).2,?_⟩
  intro a ha
  by_contra hn
  change B.affineProjection a = z at ha
  exact ht' ⟨a,⟨by rw [mem_preimage,ha]; exact hz,hn⟩,ha⟩

end Equations

end CheegerColding.GrowthFieldGenerators

end KahlerRigidity
