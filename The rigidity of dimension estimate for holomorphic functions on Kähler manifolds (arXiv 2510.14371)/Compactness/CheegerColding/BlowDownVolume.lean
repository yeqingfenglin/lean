import CheegerColding.BlowDownPointed
import CheegerColding.EuclideanVolume

/-!
# Euclidean volume convergence in the approximation convention

The scales are arbitrary and the centers need no drift control.
The comparison estimate follows by a diagonal argument. The definitions
for real dimension twice the complex dimension match the Kähler application.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding.BlowDown

universe u
variable {m : ℕ} {X : Type u} [MetricSpace X] {p : X}
    {Z : Type*} [MetricSpace Z] {o : Z}


open PoincareMT RiemannianMetric

variable [MeasurableSpace X] [BorelSpace X]
  {r : ℕ → Ioi (0 : ℝ)} {f : ℕ → Z → X}

/-- Form the sequence of scaled Riemannian spaces with the original
volumes multiplied by the inverse power of the scale. -/
theorem Approximates.measured_models (h : Approximates o r f) (M : RicciModel m 0 X) :
    ∃ (W : ℕ → Type u) (_ : ∀ i, MetricSpace (W i)) (_ : ∀ i, MeasurableSpace (W i))
        (_ : ∀ i, BorelSpace (W i)) (N : ∀ i, RicciModel m 0 (W i)) (c : ∀ i, W i)
        (L : PointedLimit o W c), ∀ i z R, (N i).volume.real (ball (L.sample i z) R) =
          M.volume.real (ball (f i z) (R*(r i).val)) / (r i).val^(m+1) := by
  have H (i : ℕ) (k : ℝ) (hk : k = 0 * (r i).val) :
      ∃ (W : Type u) (_ : MetricSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
        (N : RicciModel m k W) (e : X ≃ W),
        (∀ a b, dist (e a) (e b) = dist a b / (r i).val) ∧
        ∀ a R, N.volume.real (ball (e a) R) =
          M.volume.real (ball a (R*(r i).val)) / (r i).val^(m+1) := by
    subst k
    exact M.exists_volume_rescaling (r i)
  choose W d b hB N e he hv using fun i => H i 0 (zero_mul _).symm
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := b
  let _ : ∀ i, BorelSpace (W i) := hB
  exact ⟨W,d,b,hB,N,_,h.pointed e he,fun i z => hv i (f i z)⟩

/-- Ball-volume convergence for every sampled center and every fixed
positive radius in a full-dimensional Euclidean model. -/
theorem Approximates.euclidean_volume (h : Approximates o r f) (M : RicciModel m 0 X)
    (hm : 0 < m) (e : Z ≃ᵢ Flat (m+1)) (z : Z) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun i => M.volume.real (ball (f i z) (R*(r i).val)) / (r i).val^(m+1))
      atTop (𝓝 (euclideanUnitBallVolume (m+1) * R^(m+1))) := by
  obtain ⟨W,d,b,hB,N,c,L,hv⟩ := h.measured_models M
  let _ : ∀ i, MetricSpace (W i) := d
  let _ : ∀ i, MeasurableSpace (W i) := b
  let _ : ∀ i, BorelSpace (W i) := hB
  exact (L.euclidean_sample_volume hm N tendsto_const_nhds e z hR).congr'
    (Eventually.of_forall fun i => hv i z R)

theorem Approximates.euclidean_unit (h : Approximates o r f) (M : RicciModel m 0 X)
    (hm : 0 < m) (e : Z ≃ᵢ Flat (m+1)) :
    Tendsto (fun i => M.volume.real (ball (f i o) (r i).val) / (r i).val^(m+1))
      atTop (𝓝 (euclideanUnitBallVolume (m+1))) := by
  simpa only [one_mul,one_pow,mul_one] using h.euclidean_volume M hm e o zero_lt_one

/-- A single sufficiently good comparison with the Euclidean model
forces the volume ratio above any prescribed strictly smaller value. -/
theorem euclidean_volume_lower (M : RicciModel m 0 X) (hm : 0 < m) (o : Z)
    (e : Z ≃ᵢ Flat (m+1)) {c : ℝ} (hc : c < euclideanUnitBallVolume (m+1)) :
    ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ ∀ (f : Z → X) (s : ℝ), 0 < s →
      BallApprox o f s R ε → c ≤ M.volume.real (ball (f o) s) / s^(m+1) := by
  by_contra! H
  choose f s hs hf hlt using fun i : ℕ =>
    H (i+1) (1/(i+1)) (by positivity) (by positivity)
  have h : Approximates o (fun i => ⟨s i,hs i⟩) f := Approximates.of_diagonal hf
  obtain ⟨i,hi⟩ := ((h.euclidean_unit M hm e).eventually (lt_mem_nhds hc)).exists
  exact (hlt i).not_ge hi.le

/-- The normalization in the complex dimension argument. -/
def volumeRatio (μ : Measure X) (n : ℕ) (p : X) (r : ℝ) : ℝ :=
  (μ (ball p r)).toReal / r^(2*n)

def EuclideanVolumeLower (μ : Measure X) (n : ℕ) (y : Z) : Prop :=
  ∃ R ε c : ℝ, 0 < R ∧ 0 < ε ∧ 0 < c ∧ ∀ (f : Z → X) (r : ℝ), 0 < r →
    BallApprox y f r R ε → c ≤ volumeRatio μ n (f y) r

/-- The full-dimensional volume hypothesis of the Kähler application
follows from Ricci nonnegativity and completeness alone. -/
theorem euclideanVolumeLower (M : RicciModel m 0 X) {n : ℕ} (hdim : m+1 = 2*n)
    (o : Flat (2*n)) : EuclideanVolumeLower M.volume n o := by
  have e : Flat (2*n) ≃ᵢ Flat (m+1) := by rw [hdim]; exact IsometryEquiv.refl _
  have hp := euclideanUnitBallVolume_pos (m+1)
  obtain ⟨R,ε,hR,hε,h⟩ := euclidean_volume_lower M (by omega) o e (half_lt_self hp)
  refine ⟨R,ε,_,hR,hε,half_pos hp,fun f r hr hf => ?_⟩
  unfold volumeRatio
  rw [← hdim]
  exact h f r hr hf

end CheegerColding.BlowDown
