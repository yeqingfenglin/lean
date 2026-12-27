import PDEWeak.RoughEstimate
import PDEWeak.RoughLocal
import PDEWeak.LLZFullNorm

/-!
# Theorem 1.2 in the full norm

Use a unit-scale translation to choose the constant before the centre of
the ball. Only the open-ball solution and the data in the statement are
inputs to the estimate.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open MeasureTheory Metric Set
open scoped ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA InteriorCMA.Density
noncomputable section
namespace PDEWeak
variable {n : ℕ} {α K m L M U : ℝ}
local notation "X" => ComplexModel n

namespace Rough

theorem mean_translate (o : X) (g : X → ℝ) :
    (⨍ z in ball (0 : X) 2, pull o 1 g z) = ⨍ z in ball o 2, g z := by
  let T := MeasurableEquiv.addLeft o
  have hm : MeasurePreserving T volume volume := measurePreserving_add_left volume o
  have he : T ⁻¹' ball o 2 = ball (0 : X) 2 := by
    ext z
    change o + z ∈ ball o 2 ↔ _
    simp [mem_ball,dist_eq_norm]
  have hg : pull o 1 g = g ∘ T := by funext z; simp [pull,T]
  have hb := hm.measure_preimage (s := ball o 2) measurableSet_ball.nullMeasurableSet
  rw [hg,← he,setAverage_eq,setAverage_eq,measureReal_def,measureReal_def,hb]
  congr 1
  exact hm.setIntegral_preimage_emb T.measurableEmbedding g _

theorem uniform_estimate (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ), BTSolution (interiorBall o) u f →
      (∀ z ∈ ball o 2, |u z| ≤ U) → GradientBound u (ball o 2) α K →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M → GradientBound u (ball o 1) 1 C := by
  obtain ⟨C,hC,h⟩ := interior_c11_rough 0 hn hα hα1 hK hm hL hU M
  refine ⟨C,hC,?_⟩
  intro o u f hs hb grad hf hfloor hl hav
  have hi : MapsTo (fun z => o + (1:ℝ) • z) (ball 0 2) (ball o 2) := by
    intro z hz
    simpa [mem_ball,dist_eq_norm] using hz
  have hv : ∀ z ∈ ball (0:X) 2, |zoom o 1 u z| ≤ U := by
    intro z hz
    simpa only [zoom,one_pow,inv_one,one_mul] using hb _ (hi hz)
  have hd : GradientBound (zoom o 1 u) (ball 0 2) α K := by
    have hd' : GradientBound u (ball o ((1:ℝ)*2)) α K := by rwa [one_mul]
    simpa only [Real.one_rpow,one_mul] using hd'.zoom one_pos
  obtain ⟨hi',hfloor'⟩ := chart_data one_pos hi hf hfloor
  have hl' : Lower 0 (root (pull o 1 f)) L := by
    change Lower 0 (pull o 1 (root f)) L
    simpa only [one_pow,one_mul] using lower_chart one_pos hi hl
  have hav' : (⨍ z in ball (0:X) 2, root (pull o 1 f) z) ≤ M :=
    (mean_translate o (root f)).trans_le hav
  have hz := (h _ _ (hs.zoom one_pos hi) hv hd hi' hfloor' hl' hav').2
  simpa only [one_mul,Real.one_rpow] using gradient_unzoom one_pos hz

theorem from_norm {o : X} {u : X → ℝ} (hα : 0 < α) (hU : 0 ≤ U)
    (hu : ContDiffOn ℝ 1 u (ball o 2))
    (h : c1HolderNorm u (ball o 2) α ≤ ENNReal.ofReal U) :
    (∀ z ∈ ball o 2, |u z| ≤ U) ∧ GradientBound u (ball o 2) α (U+1) := by
  have h0 : supNormOn u (ball o 2) ≤ ENNReal.ofReal U :=
    (le_add_right (le_add_right le_rfl)).trans h
  have h1 : holderSeminormOn (fderiv ℝ u) (ball o 2) α ≤ ENNReal.ofReal (U+1) :=
    (le_add_left le_rfl).trans (h.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  refine ⟨?_,?_,(holderSeminormOn_le_iff hα.le (by positivity)).mp h1⟩
  · simpa only [Real.norm_eq_abs] using (supNormOn_le_iff hU).mp h0
  exact fun _ hz => (hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero

end Rough

/-- Theorem 1.2 of arXiv:2611.41865. The bound is uniform in the centre,
the potential and the integrable density. The lower bound on the Laplacian
of the density root is distributional. -/
theorem interior_c11_full_norm (hn : 2 ≤ n)
    (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1) (hU : 0 ≤ U)
    (hm : 0 < m) (hL : 0 ≤ L) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ), BTSolution (interiorBall o) u f →
      ContDiffOn ℝ 1 u (ball o 2) → c1HolderNorm u (ball o 2) α ≤ ENNReal.ofReal U →
      IntegrableOn f (ball o 2) volume →
      (∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z) → Lower o (root f) L →
      (⨍ z in ball o 2, root f z) ≤ M →
      ContDiffOn ℝ 1 u (ball o 1) ∧ c1HolderNorm u (ball o 1) 1 ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := Rough.uniform_estimate hn hα hα1
    (show 0 < U+1 by positivity) hm hL hU M
  refine ⟨U+U+C,by positivity,?_⟩
  intro o u f hs hu hsize hf hfloor hl hav
  obtain ⟨hb,hd⟩ := Rough.from_norm (alpha_positive hn hα) hU hu hsize
  have hg := h o u f hs hb hd hf hfloor hl hav
  have hi : ball o 1 ⊆ ball o 2 := ball_subset_ball (by norm_num)
  have h0 : supNormOn (fderiv ℝ u) (ball o 2) ≤ ENNReal.ofReal U :=
    (le_add_right (le_add_left le_rfl)).trans hsize
  refine ⟨hu.mono hi,?_⟩
  rw [c1HolderNorm,ENNReal.ofReal_add (by positivity) hC.le,ENNReal.ofReal_add hU hU]
  refine add_le_add (add_le_add ((supNormOn_le_iff hU).mpr ?_) ((supNormOn_le_iff hU).mpr ?_))
    ((holderSeminormOn_le_iff zero_le_one hC.le).mpr hg.holder)
  · intro z hz
    simpa only [Real.norm_eq_abs] using hb z (hi hz)
  exact fun z hz => (supNormOn_le_iff hU).mp h0 z (hi hz)

end PDEWeak
