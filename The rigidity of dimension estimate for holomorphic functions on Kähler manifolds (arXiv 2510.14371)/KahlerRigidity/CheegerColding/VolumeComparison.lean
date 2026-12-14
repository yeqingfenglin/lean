import KahlerRigidity.CheegerColding.Diagonal
import KahlerRigidity.CheegerColding.Volume

/-!
# Excluding a full-dimensional Euclidean tangent under volume collapse

The metric diagonal argument and the volume estimate are combined at a
fixed radius and tolerance. This permits the center displacement bound to
depend on both. The Euclidean lower volume estimate (or, alternatively,
the volume convergence theorem) is an explicit geometric input.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [MeasurableSpace X] {μ : Measure X} {n k : ℕ} {p : X} {o q : Z} {y : Y}

/-- The weak quantitative consequence of Euclidean volume convergence
needed here. The intended model is Euclidean space of real dimension `2*n`. -/
def EuclideanVolumeLower (μ : Measure X) (n : ℕ) (y : Y) : Prop :=
  ∃ R ε c : ℝ, 0 < R ∧ 0 < ε ∧ 0 < c ∧ ∀ (f : Y → X) (r : ℝ), 0 < r →
    BallApprox y f r R ε → c ≤ volumeRatio μ n (f y) r

/-- At each precision, one may arrange both a prescribed minimum scale
and a prescribed upper bound on the volume ratio. -/
theorem exists_approx_small_ratio (bg : BishopGromov μ n p)
    (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤) (h : ¬MaximalVolumeGrowth μ n)
    (hlim : AtInfinity p o) (ht : TangentAt q y)
    (R ε c L : ℝ) (hR : 0 < R) (hε : 0 < ε) (hc : 0 < c) :
    ∃ (r : ℝ) (f : Y → X), 0 < r ∧ L < r ∧ BallApprox y f r R ε ∧
      volumeRatio μ n (f y) r < c := by
  obtain ⟨C, _, hC⟩ := fixed_tolerance hlim ht R hR ε hε
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_volumeRatio_lt_moving bg hf h C c hc)
  obtain ⟨r, f, hr, hlarge, hcenter, happ⟩ := hC (max L B)
  obtain ⟨hL, hBr⟩ := max_lt_iff.mp hlarge
  exact ⟨r, f, hr, hL, happ, hB r hBr.le (f y) hcenter⟩

/-- A Euclidean regular tangent in a collapsed limit must have dimension
strictly smaller than the ambient dimension, given the quantitative lower
volume estimate in the case of equality. -/
theorem dimension_lt_of_tangent (bg : BishopGromov μ n p)
    (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤) (h : ¬MaximalVolumeGrowth μ n)
    (hlim : AtInfinity p o) (ht : TangentAt q y)
    (hk : k ≤ 2*n) (hvol : k = 2*n → EuclideanVolumeLower μ n y) : k < 2*n := by
  refine lt_of_le_of_ne hk fun he => ?_
  obtain ⟨R, ε, c, hR, hε, hc, lower⟩ := hvol he
  obtain ⟨r, f, hr, _, happ, hsmall⟩ :=
    exists_approx_small_ratio bg hf h hlim ht R ε c 0 hR hε hc
  exact hsmall.not_ge (lower f r hr happ)

/-- One can choose a diagonal sequence on which volume collapse persists.
This does not assert collapse on arbitrary diagonals with moving centers. -/
theorem collapsed_blowDown (bg : BishopGromov μ n p)
    (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤) (h : ¬MaximalVolumeGrowth μ n)
    (hlim : AtInfinity p o) (ht : TangentAt q y) :
    ∃ D : BlowDown X y, Tendsto (fun i => volumeRatio μ n (D.center i) (D.scale i))
      atTop (𝓝 0) := by
  have hseq (i : ℕ) := exists_approx_small_ratio bg hf h hlim ht
    ((i : ℝ)+1) (1 / ((i : ℝ)+1)) (1 / ((i : ℝ)+1)) i
    (by positivity) (by positivity) (by positivity)
  choose r f hr hi happ hsmall using hseq
  refine ⟨BlowDown.ofApproximations r f hr hi happ, ?_⟩
  exact squeeze_zero (fun i => volumeRatio_nonneg μ n (f i y) (hr i))
    (fun i => (hsmall i).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Sequential volume convergence on full-dimensional Euclidean limits
suffices in place of a quantitative lower bound on individual balls. -/
theorem dimension_lt_of_volume_convergence (bg : BishopGromov μ n p)
    (hf : ∀ r : ℝ, 0 < r → μ (ball p r) ≠ ⊤) (h : ¬MaximalVolumeGrowth μ n)
    (hlim : AtInfinity p o) (ht : TangentAt q y) (hk : k ≤ 2*n)
    (hvol : k = 2*n → ∀ D : BlowDown X y, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun i => volumeRatio μ n (D.center i) (D.scale i)) atTop (𝓝 c)) :
    k < 2*n := by
  refine lt_of_le_of_ne hk fun he => ?_
  obtain ⟨D, hzero⟩ := collapsed_blowDown bg hf h hlim ht
  obtain ⟨c, hc, hpos⟩ := hvol he D
  exact hc.ne (tendsto_nhds_unique hzero hpos)

end KahlerRigidity.CheegerColding
