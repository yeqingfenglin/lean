import CheegerColding.UniformTangent
import CheegerColding.FlatRigidity
import CheegerColding.TangentSplitting
import CheegerColding.EuclideanDensity

/-!
# Almost everywhere regularity in noncollapsed Ricci limits

At points with stable positive moving density, the ordinary tangent
sequence is noncollapsed. Every pair in the tangent lies on a complete
line, so the splitting theorem identifies the tangent with Euclidean
space. The Euclidean volume theorem then fixes the density.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}

variable {T : Type*} [MetricSpace T] [ProperSpace T] {v : T}

theorem TangentAt.dimension_of_density (A : TangentAt z v)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) {θ : ℝ} (hp : 0 < θ)
    (hθ : Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 θ))
    {U : Set T} (hU : IsOpen U) (hne : U.Nonempty) :
    dimH U = ↑(m+1 : ℕ) := by
  obtain ⟨Z,d,b,hb,q,κ,N,hκ,⟨P⟩,hvol⟩ := A.smooth_volume M hk H hθ
  obtain ⟨C,hC⟩ := hκ.bddAbove_range
  have ht := hvol 1 zero_lt_one
  rw [one_pow,mul_one] at ht
  have h₁ := mul_pos hp (euclideanUnitBallVolume_pos (m+1))
  exact P.dimension_of_noncollapse N (K := C) (fun i => hC (mem_range_self i))
    (half_pos h₁) ((ht.eventually (lt_mem_nhds (half_lt_self h₁))).mono fun _ h => h.le) hU hne

theorem TangentAt.euclidean_of_moving_density [μ.IsOpenPosMeasure]
    (A : TangentAt z v) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) {θ : ℝ}
    (hp : 0 < θ) (hθ : HasMovingDensity (m+1) K μ z θ) :
    Nonempty (T ≃ᵢ EuclideanSpace ℝ (Fin (m+1))) := by
  let _ := H.regular
  obtain ⟨hc,hu⟩ := H.ordinary_bounds M hk
  obtain ⟨_,hpos,_,hd,_⟩ := hc.density (by omega) z (hu z)
  have hdim := A.dimension_of_density M hk H hpos.1 hd isOpen_univ ⟨v,mem_univ v⟩
  have hs := L.hasSegments (fun i => (M i).hasSegments)
  have hT := A.limit.hasSegments (fun _ => Rescaling.hasSegments hs _)
  have hl := hT.complete_lines (A.uniform_extension M hk H hp hθ)
  have hsplit : SplitsLines T := by
    intro γ hγ
    obtain ⟨e,he,_⟩ := A.splitting L hm M hk hγ
    exact ⟨e,he⟩
  exact hsplit.euclidean hl v hdim

universe w

/-- The tangent space and the choice of scales are universally quantified
inside the almost-everywhere assertion. -/
def IsRegularPoint (n : ℕ) {Y : Type*} [MetricSpace Y] (z : Y) : Prop :=
  ∀ (T : Type w) [MetricSpace T] [ProperSpace T] (v : T), TangentAt z v →
    Nonempty (T ≃ᵢ EuclideanSpace ℝ (Fin n))

theorem MeasuredLimit.ae_regular [μ.IsOpenPosMeasure] (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    ∀ᵐ z ∂μ, IsRegularPoint.{w} (m+1) z := by
  let _ := H.regular
  obtain ⟨hc,hu⟩ := H.ordinary_bounds M hk
  filter_upwards [hc.ae_moving_density (by omega) hu] with z hz
  obtain ⟨θ,hθ,hd⟩ := hz
  intro T _ _ v A
  exact A.euclidean_of_moving_density hm M hk H hθ.1 hd

theorem MeasuredLimit.ae_unit_density [μ.IsOpenPosMeasure] (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    ∀ᵐ z ∂μ, Tendsto (volumeRatio (m+1) K μ z) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun r => μ.real (ball z r) / (euclideanUnitBallVolume (m+1) * r^(m+1)))
        (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [H.ae_regular hm M hk] with z hz
  obtain ⟨T,d,v,hT,_,⟨A⟩⟩ := L.exists_tangent M hk z
  let _ := hT
  obtain ⟨e⟩ := hz T v A
  exact A.euclidean_density hm M hk H e

theorem PointedLimit.noncollapsed_regular (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {a : ℝ} (ha : 0 < a) (hnc : ∀ᶠ i in atTop, a ≤ (M i).volume.real (ball (p i) 1)) :
    ∀ᵐ z ∂(μH[((m+1:ℕ):ℝ)] : Measure Y), IsRegularPoint.{w} (m+1) z := by
  obtain ⟨φ,μ,hφ,⟨H⟩,hreg,hcomp,h₁,_,_⟩ := L.raw_volume M hk
  let _ := hreg
  obtain ⟨hunit,hpos⟩ := h₁ a ha hnc
  let _ := hpos
  have hac := (hcomp.hausdorff_control (by omega) (ha.trans_le hunit)).2.1
  exact hac.ae_le (H.ae_regular hm (fun i => M (φ i)) (fun i => hk _))

end CheegerColding
