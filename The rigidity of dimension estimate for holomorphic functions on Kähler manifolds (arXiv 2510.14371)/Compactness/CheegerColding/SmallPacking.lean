import CheegerColding.LargePacking
import CheegerColding.MovingVertex

/-!
# Concentrating a separated family at a common density

The scale of each packing is chosen after the common tolerance and
its uniform density radius. Every extracted subsequence therefore
retains the power law at each mark and at the origin.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    {A : Set Y} {N n : ℕ} {t : ℝ} {d : ℝ≥0}

structure SmallPacking (n N : ℕ) (μ : Measure Y) (A : Set Y) (t : ℝ) where
  center : ℕ → Y
  mem : ∀ i, center i ∈ A
  scale : ℕ → Ioi (0:ℝ)
  bound : ∀ i, (scale i).val ≤ 1
  vanishes : Tendsto (fun i => (scale i).val) atTop (𝓝 0)
  mark : ℕ → Fin N → Y
  close : ∀ i a, dist (mark i a) (center i) ≤ (scale i).val
  apart : ∀ i a b, a ≠ b → t * (scale i).val < dist (mark i a) (mark i b)
  coeff : ℝ
  positive : 0 < coeff
  volumes : ∀ φ : ℕ → ℕ, StrictMono φ →
    PowerAtScales n μ (center ∘ φ) (fun i => (scale (φ i)).val) coeff ∧
    ∀ a, PowerAtScales n μ (fun i => mark (φ i) a) (fun i => (scale (φ i)).val) coeff

theorem small_packing_of_dimension [SecondCountableTopology Y] (hA : (d:ℝ≥0∞) < dimH A)
    (h : ∀ x ∈ A, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun r => μ.real (ball x r) / r^n) (𝓝[>] 0) (𝓝 c))
    (ht : t ∈ Ioo (0:ℝ) 1) (hd : (N:ℝ) * t^(d:ℝ) ≤ 1) :
    Nonempty (SmallPacking n (N+1) μ A t) := by
  let f (x : Y) (r : ℝ) := μ.real (ball x r) / r^n
  obtain ⟨c,hc,hc'⟩ := large_uniform_level hA (f := f) h
  let b (i : ℕ) := (i:ℝ)+1
  have hb (i : ℕ) : 0 < b i := by unfold b; positivity
  have hb' : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose R hR hdim using fun i => hc' _ (one_div_pos.mpr (hb i))
  choose z hz r hr hr' u hu hbnd hsep using fun i => large_packing (hdim i)
    (lt_min (one_div_pos.mpr (hb i)) (div_pos (hR i) (hb i))) ht hd
  have hle (i : ℕ) : r i ≤ 1/b i := (hr' i).trans (min_le_left _ _)
  have hv : Tendsto (fun i => 1/b i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hb'
  refine ⟨⟨z,fun i => (hz i).1,fun i => ⟨r i,hr i⟩,
    fun i => (hle i).trans ((div_le_one (hb i)).mpr (by simp [b])),
    squeeze_zero (fun i => (hr i).le) hle hv,u,hbnd,hsep,c,hc,?_⟩⟩
  intro φ hφ
  have hh (y : ℕ → Y) (hy : ∀ i, y i ∈ uniformLevel f c (1/b i) (R i)) :
      PowerAtScales n μ (y ∘ φ) (r ∘ φ) c := by
    apply PowerAtScales.of_uniform (fun i => hr _) (hv.comp hφ.tendsto_atTop)
      (hb'.comp hφ.tendsto_atTop)
    intro i s hs hs'
    apply hy _ s hs
    refine hs'.trans ?_
    exact (le_div_iff₀' (hb _)).mp ((hr' _).trans (min_le_right _ _))
  exact ⟨hh z (fun i => (hz i).2),fun a => hh (fun i => u i a) (fun i => (hu i a).2)⟩

end CheegerColding