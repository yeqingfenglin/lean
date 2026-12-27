import PDEWeak.LLZScale

/-!
# Local Lipschitz regularity of the gradient for rough density data

The inverse chart sends a nonnegative smooth test to a nonnegative
smooth test in the original domain. Multiplication by the square of the
radius cancels the two derivatives in the Laplacian. The resulting bound
applies on charts of arbitrary sufficiently small positive radius.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Filter Metric Set MeasureTheory TopologicalSpace Laplacian InteriorCMA
open InteriorCMA.Density
open scoped Topology ENNReal ContDiff
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.Rough
open BTScale
variable {n : ℕ} {p o : ComplexModel n} {u g f : ComplexModel n → ℝ}
  {a α K m L : ℝ}
local notation "X" => ComplexModel n

private theorem chart_integral (ha : 0 < a)
    (hmap : MapsTo (chart p ha) (ball 0 2) (ball o 2))
    {w : X → ℝ} (hw : ∀ y, y ∉ (domain (chart p ha) (interiorBall 0) : Set X) → w y = 0) :
    (∫ z in ball (0:X) 2, w (chart p ha z)) =
      (factor n a).toReal * ∫ y in ball o 2, w y := by
  let e := chart p ha
  let V := interiorBall (0:X)
  let W : Set X := domain e V
  have hi : W ⊆ ball o 2 := hmap.image_subset
  have he : (∫ y in W, w y) = ∫ y in ball o 2, w y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hw,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hw y (fun h => hy (hi h)))]
  change (∫ z in (V : Set X), w (e z)) = _
  rw [← e.measurableEmbedding.integral_map,map_volume,integral_smul_measure,smul_eq_mul,he]

/-- The distributional density bound scales with the square of the radius. -/
theorem lower_chart (ha : 0 < a)
    (hmap : MapsTo (fun z => p + a • z) (ball 0 2) (ball o 2)) (hl : Lower o g L) :
    Lower 0 (pull p a g) (a^2*L) := by
  let e := chart p ha
  let W : Set X := domain e (interiorBall 0)
  change MapsTo e (ball 0 2) (ball o 2) at hmap
  have hi : W ⊆ ball o 2 := hmap.image_subset
  intro φ hφ hs hpos
  let ψ : X → ℝ := fun y => a^2 * φ (e.symm y)
  have hc : ContDiff ℝ ∞ ψ := by
    have he : ContDiff ℝ ∞ e.symm := by
      change ContDiff ℝ ∞ (fun y : X => a⁻¹ • (y-p))
      fun_prop
    exact contDiff_const.mul (hφ.comp he)
  have ht : tsupport ψ ⊆ W := by
    have hsub : tsupport ψ ⊆ e.symm ⁻¹' tsupport φ := by
      apply closure_minimal _ ((isClosed_tsupport φ).preimage e.symm.continuous)
      intro y hy
      exact subset_tsupport φ (show φ (e.symm y) ≠ 0 from fun h =>
        hy (show a^2 * φ (e.symm y) = 0 by rw [h,mul_zero]))
    intro y hy
    exact ⟨e.symm y,hs (hsub hy),e.apply_symm_apply y⟩
  have hψ (y : X) : 0 ≤ ψ y := mul_nonneg (sq_nonneg _) (hpos _)
  have hψ' (z : X) : ψ (e z) = a^2 * φ z := by simp only [ψ,e.symm_apply_apply]
  have hz : zoom p a ψ = φ := by
    funext z
    change (a^2)⁻¹ * ψ (e z) = φ z
    rw [hψ',inv_mul_cancel_left₀ (sq_pos_of_pos ha).ne']
  have hΔ (z : X) : Δ ψ (e z) = Δ φ z := by
    have hφ2 := hφ.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have hψ2 := hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    rw [laplacian_trace hψ2,laplacian_trace hφ2,← hz,complexHessian_zoom hψ2 ha]
    rfl
  have hleft := chart_integral ha hmap (w := ψ)
    (fun _ hy => by_contra fun h => hy (ht (subset_tsupport ψ h)))
  have hright := chart_integral ha hmap (w := fun y => g y * Δ ψ y) (by
    intro y hy
    have h0 : ψ =ᶠ[𝓝 y] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (ht h))
    rw [(InnerProductSpace.laplacian_congr_nhds h0).eq_of_nhds]
    simp)
  have hscaled := mul_le_mul_of_nonneg_left (hl ψ hc (ht.trans hi) hψ)
    (ENNReal.toReal_nonneg (a := factor n a))
  rw [← hright,mul_left_comm,← hleft] at hscaled
  change -L * (∫ z in ball (0:X) 2, ψ (e z)) ≤
    ∫ z in ball (0:X) 2, pull p a g z * Δ ψ (e z) at hscaled
  simp_rw [hψ',hΔ] at hscaled
  rw [integral_const_mul,← mul_assoc,mul_comm (-L),mul_neg] at hscaled
  exact hscaled

theorem chart_data (ha : 0 < a)
    (hmap : MapsTo (fun z => p + a • z) (ball 0 2) (ball o 2))
    (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ x ∂volume.restrict (ball o 2), m ≤ root f x) :
    IntegrableOn (pull p a f) (ball 0 2) volume ∧
      (∀ᵐ x ∂volume.restrict (ball 0 2), m ≤ root (pull p a f) x) := by
  let e := chart p ha
  let V := interiorBall (0:X)
  change MapsTo e (ball 0 2) (ball o 2) at hmap
  have hi : (domain e V : Set X) ⊆ ball o 2 := hmap.image_subset
  constructor
  · change Integrable (f ∘ e) (volume.restrict (V : Set X))
    rw [← e.measurableEmbedding.integrable_map_iff,map_volume]
    exact (hf.mono_set hi).smul_measure ENNReal.ofReal_ne_top
  · apply ae_of_ae_map (f := e) (p := fun z => m ≤ root f z)
      e.measurableEmbedding.measurable.aemeasurable
    change ∀ᵐ z ∂Measure.map e (volume.restrict (V : Set X)), m ≤ root f z
    rw [map_volume]
    exact Measure.ae_smul_measure (ae_mono (Measure.restrict_mono hi le_rfl) hfloor) _

/-- Localization of the fixed-ball estimate. Its numerical constant may
depend on the chosen chart. -/
theorem local_gradient (hK : 0 < K) (hL : 0 ≤ L)
    (hs : BTSolution (interiorBall o) u f) (grad : GradientBound u (ball o 2) α K)
    (hf : IntegrableOn f (ball o 2) volume)
    (hfloor : ∀ᵐ x ∂volume.restrict (ball o 2), m ≤ root f x) (hl : Lower o (root f) L)
    (est : ∀ (v f : X → ℝ) (K L : ℝ), 0 < K → 0 ≤ L →
      BTSolution (interiorBall 0) v f → GradientBound v (ball 0 2) α K →
      IntegrableOn f (ball 0 2) volume →
      (∀ᵐ x ∂volume.restrict (ball 0 2), m ≤ root f x) → Lower 0 (root f) L →
      ∃ C : ℝ, 0 < C ∧ GradientBound v (ball 0 1) 1 C) :
    ∀ x ∈ ball o 2, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ball x r ⊆ ball o 2 ∧
      GradientBound u (ball x r) 1 C := by
  intro x hx
  let a := (2-dist x o)/4
  have ha : 0 < a := div_pos (sub_pos.mpr (mem_ball.mp hx)) (by norm_num)
  have hp : x ∈ ball o (2-2*a) := mem_ball.mpr (by unfold a; linarith [mem_ball.mp hx])
  have hm : MapsTo (fun z => x + a • z) (ball (0:X) 2) (ball o 2) :=
    fun _ hz => chart_inside hp (zoom_mem x ha hz)
  obtain ⟨hi,hf'⟩ := chart_data ha hm hf hfloor
  obtain ⟨C,hC,hg⟩ := est (zoom x a u) (pull x a f) (a^(-(1-α))*K) (a^2*L)
    (by positivity) (by positivity) (hs.zoom ha hm) (grad.chart ha hp) hi hf'
    (lower_chart ha hm hl)
  have h := gradient_unzoom ha hg
  rw [mul_one,sub_self,Real.rpow_zero,one_mul] at h
  exact ⟨a,C,ha,hC,(ball_subset_ball (by linarith : a ≤ a*2)).trans (chart_inside hp),h⟩

end PDEWeak.Rough
