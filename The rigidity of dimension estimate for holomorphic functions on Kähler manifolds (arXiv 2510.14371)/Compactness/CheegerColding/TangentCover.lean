import CheegerColding.SmallCovers
import CheegerColding.BallUnionTransfer
import CheegerColding.PointedDiagonal

/-!
# A scale-invariant covering estimate along any Euclidean tangent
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
    {w : ℕ → ℝ≥0∞} {q : ℝ} {j : ℕ}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V]

theorem TangentAt.cover_bound (A : TangentAt z (0:V)) (eV : OrthonormalBasis (Fin j) ℝ V)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (hw : ∀ i, w i ≠ ⊤) (H : MeasuredLimit L (fun i => w i • (M i).volume) μ)
    (hq : 0 < q) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ i in atTop,
      ∀ (I : Finset ℕ) (b : ℕ → Y) (s : ℕ → ℝ),
        (∀ l ∈ I, 0 < s l ∧ s l ≤ (A.scale i).val) →
        (∑ l ∈ I, (s l)^j) ≤ τ * (A.scale i).val^j →
        μ (ball z (1/4*(A.scale i).val) ∩ ballUnion I b s) ≤
          ENNReal.ofReal q * μ (ball z (1/4*(A.scale i).val)) := by
  obtain ⟨τ,hτ,h⟩ := euclidean_cover_bound.{v,u} hm j hq
  refine ⟨τ,hτ,?_⟩
  by_contra! hbad
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop hbad
  choose I b s hs hs' hμ using hφ'
  let r (i : ℕ) := A.scale (φ i)
  let ρ (i : ℕ) := (r i).val
  have hr (i : ℕ) : 0 < ρ i := (r i).property
  have ht' : Tendsto ρ atTop (𝓝 0) := A.vanishes.comp hφ.tendsto_atTop
  let B := A.limit.subseq hφ
  have hP (i : ℕ) := H.eventually_ballUnion M hk hw
    (mul_pos (by norm_num : (0:ℝ) < 1/4) (hr i)) (q := q) (hμ i)
  choose Z dZ bZ hZ N e he' heV using fun i j => (M j).exists_set_rescaling (r i)
  let _ : ∀ i j, MetricSpace (Z i j) := dZ
  let _ : ∀ i j, MeasurableSpace (Z i j) := bZ
  let _ : ∀ i j, BorelSpace (Z i j) := hZ
  let p' (i j : ℕ) := e i j (L.sample j z)
  let C (i : ℕ) : PointedLimit (⟨z⟩ : Rescaling Y (r i)) (Z i) (p' i) :=
    (L.recenter z).scaleEquiv (r i) (e i) (he' i)
  obtain ⟨n,hn,P,_⟩ := B.diagonal_with_sample C hP
  have hk' : Tendsto (fun i => k (n i) * ρ i) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => K*ρ i) atTop (𝓝 0) := by simpa using ht'.const_mul K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (N i (n i)).nonneg) (fun i => mul_le_mul_of_nonneg_right (hk _) (hr i).le)
  obtain ⟨i,hi⟩ := (h eV P (fun i => N i (n i)) hk').exists
  let E := e i (n i)
  have ht : ∀ l ∈ I i, 0 < s i l / ρ i ∧ s i l / ρ i ≤ 1 := fun l hl =>
    ⟨div_pos (hs i l hl).1 (hr i),(div_le_one (hr i)).mpr (hs i l hl).2⟩
  have hsum : (∑ l ∈ I i, (s i l / ρ i)^j) ≤ τ := by
    simp_rw [div_pow]
    rw [← Finset.sum_div,div_le_iff₀ (pow_pos (hr i) _)]
    exact hs' i
  have hv := hi (I i) (E ∘ (L.sample (n i) ∘ b i)) (fun l => s i l / ρ i) ht hsum
  change (N i (n i)).volume (ball (E (L.sample (n i) z)) (1/4) ∩
    ballUnion (I i) (E ∘ (L.sample (n i) ∘ b i)) (fun l => s i l / ρ i)) ≤
    ENNReal.ofReal q * (N i (n i)).volume (ball (E (L.sample (n i) z)) (1/4)) at hv
  unfold E at hv
  rw [heV,heV,preimage_inter,preimage_scaled_ball (hr i) (he' i (n i)),
    preimage_scaled_ballUnion (hr i) (he' i (n i)),mul_left_comm (ENNReal.ofReal q)] at hv
  have hp : 0 < (r i).val := hr i
  exact (ENNReal.mul_lt_mul_right (by positivity : ENNReal.ofReal (r i).val⁻¹ ^ (m+1) ≠ 0)
    (by finiteness) (hn i)).not_ge hv

end CheegerColding