import CheegerColding.SourceSlopes
import CheegerColding.RescaledSlopes
import CheegerColding.EuclideanPoleEstimate
import CheegerColding.PointedDiagonal

/-!
# Uniform estimates for actual distance coordinates in the limit space

Each pole on a shrinking ball is sampled from the given Euclidean tangent.
A diagonal of rescaled smooth models keeps the labels exactly. This avoids
any need to identify the limit of a rescaled sequence of measures.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

universe u v
variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
    {X : ℕ → Type u} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
    {w : ℕ → ℝ≥0∞} {ε q : ℝ}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V]

theorem TangentAt.pole_estimate (A : TangentAt z (0:V)) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ t : ℝ, 6 < t ∧ ∀ {a b d : V} {c : ℝ},
      ‖a‖ = 1 → ‖b‖ = 1 → ‖d‖ = 1 → 0 ≤ c → c ≤ 2 → c • d = a + b →
      ∀ᶠ i in atTop, μ (slopeBad z (1/32*(A.scale i).val) (1/16*(A.scale i).val) ε 0
        (poleRelation (A.limit.sample i (t • a)).val (A.limit.sample i (t • b)).val
          (A.limit.sample i (t • d)).val c)) ≤
        ENNReal.ofReal q * μ (ball z (1/32*(A.scale i).val)) := by
  obtain ⟨t,ht,h⟩ := euclidean_pole_estimate.{v,u} hm hε hq
  refine ⟨t,ht,?_⟩
  intro a b d c ha hb hd hc hc' he
  by_contra! hbad
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hbad
  let r (i : ℕ) := A.scale (φ i)
  let ρ (i : ℕ) := (r i).val
  have hr (i : ℕ) : 0 < ρ i := (r i).property
  have ht' : Tendsto ρ atTop (𝓝 0) := A.vanishes.comp hφ.tendsto_atTop
  let B := A.limit.subseq hφ
  let f (i : ℕ) (u : V) := (B.sample i (t • u)).val
  have hP (i : ℕ) := H.eventually_violations M hk hw
    (mul_pos (by norm_num : (0:ℝ) < 1/32) (hr i))
    (mul_pos (by norm_num : (0:ℝ) < 1/16) (hr i))
    hε hc hc' (a := f i a) (b := f i b) (d := f i d) (z := z) (q := q) (hφ' i)
  choose Z dZ bZ hZ N e he' heV using fun i j => (M j).exists_set_rescaling (r i)
  let _ : ∀ i j, MetricSpace (Z i j) := dZ
  let _ : ∀ i j, MeasurableSpace (Z i j) := bZ
  let _ : ∀ i j, BorelSpace (Z i j) := hZ
  let p' (i j : ℕ) := e i j (L.sample j z)
  let C (i : ℕ) : PointedLimit (⟨z⟩ : Rescaling Y (r i)) (Z i) (p' i) :=
    (L.recenter z).scaleEquiv (r i) (e i) (he' i)
  obtain ⟨j,hj,P,hB⟩ := B.diagonal_with_sample C hP
  have hk' : Tendsto (fun i => k (j i) * ρ i) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => K*ρ i) atTop (𝓝 0) := by simpa using ht'.const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (N i (j i)).nonneg) (fun i => mul_le_mul_of_nonneg_right (hk _) (hr i).le)
  obtain ⟨i,hi⟩ := (h P (fun i => N i (j i)) hk' ha hb hd hc hc' he).exists
  rw [hB,hB,hB] at hi
  let E := fun x => e i (j i) (L.sample (j i) x)
  change (N i (j i)).volume (slopeBad (E z) (1/32) (1/16) ε 0
    (poleRelation (E (f i a)) (E (f i b)) (E (f i d)) c)) ≤
    ENNReal.ofReal q * (N i (j i)).volume (ball (E z) (1/32)) at hi
  unfold E at hi
  rw [heV,heV,preimage_scaled_slopeBad (hr i) (he' i (j i)),
    preimage_scaled_ball (hr i) (he' i (j i)),mul_left_comm (ENNReal.ofReal q)] at hi
  have hp : 0 < (r i).val := hr i
  exact (ENNReal.mul_lt_mul_right (by positivity : ENNReal.ofReal (r i).val⁻¹ ^ (m+1) ≠ 0)
    (by finiteness) (hj i)).not_ge hi

end CheegerColding
