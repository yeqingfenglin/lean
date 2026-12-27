import PDEWeak.RoughHarnackSource

/-!
# The weak Harnack estimate in complex coordinates

The coordinate isometry preserves both the ball suprema and the averages
with respect to volume. The resulting constant is independent of the
centre, the function and the radius.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Metric MeasureTheory Set KEBall
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Annuli
noncomputable section
namespace PDEWeak

variable {n : ℕ}

private theorem coord_average (g : ComplexModel n → ℝ) (x : ComplexModel n) (s : ℝ) :
    (⨍ z in ball ((complexCoordinates n).symm x) s, g (complexCoordinates n z)) =
      ⨍ z in ball x s, g z := by
  let e := complexCoordinates n
  have he : e ⁻¹' ball x s = ball (e.symm x) s := by
    ext z
    rw [mem_preimage,mem_ball,mem_ball,← e.isometry.dist_eq z (e.symm x),e.apply_symm_apply]
  have hm : MeasurePreserving e volume volume := complexCoordinates_measurePreserving n
  have hb := hm.measure_preimage (s := ball x s) measurableSet_ball.nullMeasurableSet
  change (⨍ z in ball (e.symm x) s, g (e z)) = _
  rw [← he,setAverage_eq,setAverage_eq,measureReal_def,measureReal_def,hb]
  congr 1
  exact hm.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding g _

/-- Uniform weak Harnack bound for locally C¹ corrected weak subsolutions. -/
theorem rough_harnack {c K S : ℝ} (hn : 2 ≤ n) (hc : 0 < c)
    (hK : 0 ≤ K) (hS : 0 ≤ S) : RoughHarnack.Estimate n c K S := by
  obtain ⟨H,hH,h⟩ := RoughHarnack.real_estimate hn hc hK hS
  refine ⟨H,hH,?_⟩
  intro o v A hv x hx s hs hs'
  let e := complexCoordinates n
  have hx' : e.symm x ∈ ball (e.symm o) 1 := by
    rw [mem_ball,e.symm.isometry.dist_eq]
    exact mem_ball.mp hx
  have hup (r : ℝ) : upper (v ∘ e) (e.symm x) r = upper v x r := by
    unfold upper
    rw [Set.image_comp,e.image_ball,e.apply_symm_apply]
  have h' := h (e.symm o) (v ∘ e) A hv (e.symm x) hx' s hs hs'
  rw [hup,hup] at h'
  exact (coord_average (fun z => upper v x (2*s) - v z) x s).symm.le.trans h'

end PDEWeak
