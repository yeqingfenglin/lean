import InteriorCMA.Interior
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Replacing an upper density bound by an integral
-/
open Metric Set MeasureTheory
open PshLines.FirstPass (ComplexModel)
open scoped Pointwise
noncomputable section
namespace InteriorCMA
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The fixed unit-ball parametrization agrees with the physical mean. -/
theorem ballMean_eq_setAverage (g : E → ℝ) (x : E) {s : ℝ} (hs : 0 < s) :
    ballMean g s x = ⨍ z in closedBall x s, g z := by
  have he : (fun z => x + z) ⁻¹' closedBall x s = closedBall (0:E) s := by
    ext z
    simp [mem_closedBall, dist_eq_norm]
  have h := (measurePreserving_add_left (volume : Measure E) x).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x).measurableEmbedding g (closedBall x s)
  rw [he] at h
  have h' := Measure.setIntegral_comp_smul_of_pos volume (fun z => g (x+z))
    (closedBall (0:E) 1) hs
  rw [smul_unitClosedBall_of_nonneg hs.le, h] at h'
  rw [ballMean,setAverage_eq,setAverage_eq,h',Measure.addHaar_real_closedBall _ _ zero_le_one,
    Measure.addHaar_real_closedBall _ _ hs.le, one_pow, one_mul, mul_inv_rev, mul_smul]

theorem measurable_ballMean {g : E → ℝ} (hg : Measurable g) (x : E) :
    Measurable (fun s : ℝ => ballMean g s x) := by
  have h : Measurable (fun p : ℝ × E => g (x+p.1 • p.2)) :=
    hg.comp (by fun_prop : Continuous (fun p : ℝ × E => x+p.1 • p.2)).measurable
  simp only [ballMean, setAverage_eq, smul_eq_mul]
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (closedBall (0:E) 1))).measurable

variable {g : E → ℝ} {x o : E} {m s : ℝ}

/-- A lower bound almost everywhere on B₂ gives a lower bound on the average. -/
theorem le_ballMean_of_ae (hs : 0 < s) (hsub : closedBall x s ⊆ ball o 2)
    (hi : IntegrableOn g (ball o 2) volume)
    (hl : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ g z) :
    m ≤ ballMean g s x := by
  have hm : (volume : Measure E) (closedBall x s) ≠ 0 :=
    (measure_closedBall_pos volume _ hs).ne'
  have ht : (volume : Measure E) (closedBall x s) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [ballMean_eq_setAverage _ _ hs]
  have h := setAverage_const hm ht m
  apply h.ge.trans
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict (integrableOn_const ht)
    (hi.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub hl))
    (inv_nonneg.mpr measureReal_nonneg)

theorem ballMean_le_on_ball (hs : 0 < s) (hsub : closedBall x s ⊆ ball o 2)
    (hi : IntegrableOn g (ball o 2) volume) (M : ℝ)
    (hu : ∀ z ∈ closedBall x s, g z ≤ M) :
    ballMean g s x ≤ M := by
  rw [ballMean_eq_setAverage _ _ hs]
  obtain ⟨z,hz,h⟩ := exists_setAverage_le (measure_closedBall_pos volume _ hs).ne'
    measure_closedBall_lt_top.ne (hi.mono_set hsub)
  exact h.trans (hu z hz)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma smaller_ball {r : ℝ} (hx : x ∈ ball o (2-r)) (hs : s ≤ r) :
    closedBall x s ⊆ ball o 2 := by
  intro z hz
  exact mem_ball.mpr (by linarith [dist_triangle z x o, mem_closedBall.mp hz, mem_ball.mp hx])

variable {n : ℕ} {a L I : ℝ}

/-- A dimension-dependent bound extracted from the total integral. -/
def rootUpper (n : ℕ) (a L I : ℝ) : ℝ :=
  ((a/2)^(2*n) * volume.real (ball (0 : ComplexModel n) 1))⁻¹ * I +
    L * (a/2)^2 / (4*((n:ℝ)+1))

/-- The root has the prescribed almost-everywhere lower bound and a
nonnegative Borel representative satisfying the mean inequality. -/
structure RootMeanData (o : ComplexModel n) (g : ComplexModel n → ℝ) (a m L I : ℝ) : Prop where
  measurable : Measurable g
  nonnegative : ∀ z ∈ ball o 2, 0 ≤ g z
  integrable : IntegrableOn g (ball o 2) volume
  mass : (∫ z in ball o 2, g z) ≤ I
  lower : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ g z
  mean : ∀ z ∈ ball o (2-a/2), ∀ s : ℝ, 0 < s → s ≤ a/2 →
    g z - L*s^2/(4*((n:ℝ)+1)) ≤ ballMean g s z

variable {y : ComplexModel n} {v : ComplexModel n → ℝ}

theorem RootMeanData.upper (h : RootMeanData y v a m L I) (ha : 0 < a)
    (z : ComplexModel n) (hz : z ∈ ball y (2-a/2)) : v z ≤ rootUpper n a L I := by
  have hp : 0 < a/2 := by positivity
  have hsub := smaller_ball hz (le_refl (a/2))
  have hb : (∫ w in closedBall z (a/2), v w) ≤ I :=
    (setIntegral_mono_set h.integrable (ae_restrict_of_forall_mem measurableSet_ball h.nonnegative)
      (Filter.Eventually.of_forall hsub)).trans h.mass
  have hd : Module.finrank ℝ (ComplexModel n) = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  unfold rootUpper
  apply sub_le_iff_le_add.mp
  refine (h.mean z hz _ hp le_rfl).trans ?_
  rw [ballMean_eq_setAverage _ _ hp, setAverage_eq, smul_eq_mul,
    Measure.addHaar_real_closedBall _ _ hp.le,hd]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- The bound and the radial integrability condition of BallRootData
follow from the integral and mean inequality alone. -/
theorem RootMeanData.toBall (h : RootMeanData y v a m L I)
    (ha : 0 < a) (hm : 0 < m) : BallRootData y v a m (rootUpper n a L I) L := by
  have hsub {z} (hz : z ∈ ball y (2-a)) {s} (hs : s ≤ a/2) :
      closedBall z s ⊆ ball y (2-a/2) := by
    intro w hw
    exact mem_ball.mpr (by linarith [mem_ball.mp hz, mem_closedBall.mp hw, dist_triangle w z y])
  have hle {z} (hz : z ∈ ball y (2-a)) {s} (hs : 0 < s) (ht : s ≤ a/2) :
      m ≤ ballMean v s z :=
    le_ballMean_of_ae hs (smaller_ball hz (by linarith)) h.integrable h.lower
  have hinner : ball y (2-a) ⊆ ball y (2-a/2) := ball_subset_ball (by linarith)
  refine ⟨fun z hz => ⟨h.nonnegative z (ball_subset_ball (by linarith) hz),
    h.upper ha z (hinner hz)⟩, ?_, fun s hs ht z hz =>
      ⟨hle hz hs ht, h.mean z (hinner hz) s hs ht⟩⟩
  intro t ht ht' z hz
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    (measurable_id.mul (measurable_ballMean h.measurable z)).aestronglyMeasurable
    (t * rootUpper n a L I)
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro s hs
  have hst := hs.2.trans ht'
  have hlo := hm.le.trans (hle hz hs.1 hst)
  have hup := ballMean_le_on_ball hs.1 (smaller_ball hz (by linarith)) h.integrable
    (rootUpper n a L I) fun w hw => h.upper ha w (hsub hz hst hw)
  change ‖s * ballMean v s z‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hs.1.le hlo)]
  exact mul_le_mul hs.2 hup hlo ht.le

end InteriorCMA
