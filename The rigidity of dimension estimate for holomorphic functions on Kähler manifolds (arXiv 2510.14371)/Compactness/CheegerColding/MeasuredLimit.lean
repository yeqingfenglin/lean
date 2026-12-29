import CheegerColding.BorelInverse
import CheegerColding.VagueBounds

/-!
# Pointed measured convergence on expanding balls

Push forward the restriction to the working ball only. Distances to the
samples control both inclusions for balls with a small radial margin.
The same return maps can be used after passage to a subsequence.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {L : PointedLimit o X p}

namespace PointedLimit.BorelInverse

variable (A : L.BorelInverse) (ν : ∀ i, Measure (X i))

def push (A : L.BorelInverse) (ν : ∀ i, Measure (X i)) (i : ℕ) : Measure Y :=
  ((ν i).restrict (closedBall (p i) (A.radius i))).map (A.pull i)

omit [BorelSpace Y] [∀ i, BorelSpace (X i)] in
theorem push_apply (i : ℕ) {s : Set Y} (hs : MeasurableSet s) :
    A.push ν i s = ν i ((A.pull i ⁻¹' s) ∩ closedBall (p i) (A.radius i)) := by
  rw [push,Measure.map_apply (A.measurable i) hs,Measure.restrict_apply (hs.preimage (A.measurable i))]

instance finite_push [∀ i, ProperSpace (X i)] [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    (i : ℕ) : IsFiniteMeasure (A.push ν i) := by
  constructor
  rw [A.push_apply ν i MeasurableSet.univ,preimage_univ,univ_inter]
  exact (isCompact_closedBall _ _).measure_lt_top

def subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) (A : L.BorelInverse) :
    (L.subseq hφ).BorelInverse where
  radius := A.radius ∘ φ
  positive i := A.positive (φ i)
  grows := A.grows.comp hφ.tendsto_atTop
  pull i := A.pull (φ i)
  measurable i := A.measurable (φ i)
  tracks R hR ε hε := hφ.tendsto_atTop.eventually (A.tracks R hR ε hε)

omit [∀ i, BorelSpace (X i)] in
theorem push_le_ball (y : Y) {r R : ℝ} (hr : r < R) :
    ∀ᶠ i in atTop, A.push ν i (closedBall y r) ≤ ν i (ball (L.sample i y) R) := by
  have hy : 0 < dist y o + 1 := by positivity
  filter_upwards [A.tracks _ hy ((R-r)/2) (by linarith)] with i hi
  rw [A.push_apply ν i measurableSet_closedBall]
  apply measure_mono
  rintro x ⟨hx,hx'⟩
  have hd := hi x hx' y (mem_closedBall.mpr (lt_add_one _).le)
  have hx₀ : A.pull i x ∈ closedBall y r := hx
  exact mem_ball.mpr (by linarith only [(abs_le.mp hd).1,mem_closedBall.mp hx₀,hr])

omit [∀ i, BorelSpace (X i)] in
theorem ball_le_push (y : Y) {r R : ℝ} (hr : r < R) :
    ∀ᶠ i in atTop, ν i (closedBall (L.sample i y) r) ≤ A.push ν i (ball y R) := by
  have hy : 0 < dist y o + 1 := by positivity
  have hyo : Tendsto (fun i => dist (L.sample i y) (p i)) atTop (𝓝 (dist y o)) := by
    simpa only [L.base] using L.dist_tendsto y o
  filter_upwards [A.tracks _ hy ((R-r)/2) (by linarith),
    hyo.eventually (gt_mem_nhds (lt_add_one _)),A.grows.eventually
      (eventually_ge_atTop (r+(dist y o+1)))] with i hi hd hg
  rw [A.push_apply ν i measurableSet_ball]
  apply measure_mono
  intro x hx
  have hx' : x ∈ closedBall (p i) (A.radius i) := mem_closedBall.mpr
    ((dist_triangle x (L.sample i y) (p i)).trans ((add_le_add (mem_closedBall.mp hx) hd.le).trans hg))
  have h := hi x hx' y (mem_closedBall.mpr (lt_add_one _).le)
  exact ⟨mem_ball.mpr (by linarith only [(abs_le.mp h).2,mem_closedBall.mp hx,hr]),hx'⟩

end PointedLimit.BorelInverse

/-- The sample maps certify metric convergence. The measurable maps
back to the limit implement convergence of the measures. -/
structure MeasuredLimit (L : PointedLimit o X p) (ν : ∀ i, Measure (X i)) (μ : Measure Y) where
  inverse : L.BorelInverse
  regular : μ.Regular
  vague : VagueLimit (inverse.push ν) μ

variable [ProperSpace Y] [∀ i, ProperSpace (X i)]
  {ν : ∀ i, Measure (X i)} [∀ i, IsFiniteMeasureOnCompacts (ν i)]

omit [∀ i, BorelSpace (X i)] in
/-- The return maps can be fixed before extracting the subsequence. -/
theorem PointedLimit.BorelInverse.exists_vague_subsequence (A : L.BorelInverse)
    (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ i in atTop, (ν i).real (ball (p i) R) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y), StrictMono φ ∧ μ.Regular ∧
      VagueLimit (fun i => A.push ν (φ i)) μ := by
  have hbound (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ i, (A.push ν i).real (closedBall o R) ≤ C := by
    obtain ⟨C,hC⟩ := hb (R+1) (by positivity)
    have hev : ∀ᶠ i in atTop, (A.push ν i).real (closedBall o R) ≤ C := by
      filter_upwards [A.push_le_ball ν o (lt_add_one R),hC] with i hi hi'
      rw [L.base] at hi
      exact (ENNReal.toReal_mono measure_ball_lt_top.ne hi).trans hi'
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    let f (i : ℕ) := (A.push ν i).real (closedBall o R)
    obtain ⟨B,hB⟩ := ((Set.finite_Iio N).image f).bddAbove
    refine ⟨max B C,fun i => ?_⟩
    rcases lt_or_ge i N with hi | hi
    · exact (hB (mem_image_of_mem f hi)).trans (le_max_left _ _)
    · exact (hN i hi).trans (le_max_right _ _)
  exact vague_subsequence o (A.push ν) hbound

/-- Mass bounds only at the marked points suffice to extract a pointed
measured subsequence. -/
theorem PointedLimit.measured_subsequence (L : PointedLimit o X p)
    (ν : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    (hb : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ i in atTop, (ν i).real (ball (p i) R) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y) (hφ : StrictMono φ),
      Nonempty (MeasuredLimit (L.subseq hφ) (fun i => ν (φ i)) μ) := by
  obtain ⟨A⟩ := L.exists_borelInverse
  obtain ⟨φ,μ,hφ,hμ,ht⟩ := A.exists_vague_subsequence ν hb
  exact ⟨φ,μ,hφ,⟨A.subseq hφ,hμ,ht⟩⟩

end CheegerColding
