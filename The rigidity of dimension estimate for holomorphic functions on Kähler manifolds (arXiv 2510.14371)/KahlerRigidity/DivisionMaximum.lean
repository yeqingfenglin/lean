import KahlerRigidity.DivisionTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Weak maximum principle for a compact perturbation

A test inequality on the zero-boundary energy space controls a smooth
background plus an energy correction. We approximate only the correction.
The positive truncation of each approximant is a legitimate compact test.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 940000

open PoincareMT PoincareMT.LeviCivitaData.Dirichlet UniformSpace
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)


variable [PreconnectedSpace X]

lemma truncation_bound {C M P : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ t : ℝ, deriv Real.smoothTransition t ≤ C)
    (hP₀ : 0 ≤ P) (hP : HasTestPoincare D Ω P)
    (q : EnergyTest D univ) (hM : ∀ x, q x ≤ M) (w : H1Zero D Ω)
    (hw : ∀ t : EnergyTest D Ω, (∀ z, 0 ≤ t z) →
      gradientEnergy D Ω w (t : H1Zero D Ω) ≤ ⟪q.laplacianLp,testToL2 D Ω t⟫_ℝ)
    (a : EnergyTest D Ω) :
    ‖testToL2 D Ω (clipped q a hM)‖ ≤ Real.sqrt P * C * ‖(a : H1Zero D Ω)-w‖ := by
  let t := clipped q a hM
  let s : H1Zero D Ω := t
  let d := (a : H1Zero D Ω)-w
  have ht := hw t fun _ => Real.smoothTransition.nonneg _
  have he : gradientEnergy D Ω s s ≤ C * gradientEnergy D Ω d s := by
    have h := clip_energy hC q a hM
    dsimp only at h
    rw [← inclusion_coe, Completion.coe_add, ← inclusion_coe, gradientEnergy_inclusion,
      map_add,add_apply,gradientEnergy_test_inclusion,gradientEnergy_inclusion,toL2_coe] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    unfold d s
    rw [map_sub,sub_apply]
    linarith only [ht]
  have he' : gradientEnergy D Ω s s ≤ (C)^2 * ‖d‖^2 := by
    have hs := gradientEnergy_self_nonneg s
    rcases hs.eq_or_lt with hz|hp
    · rw [← hz]
      positivity
    refine le_of_mul_le_mul_right ?_ hp
    calc
      _ = (gradientEnergy D Ω s s)^2 := (pow_two _).symm
      _ ≤ (C * gradientEnergy D Ω d s)^2 := pow_le_pow_left₀ hs he 2
      _ ≤ (C)^2 * ‖d‖^2 * gradientEnergy D Ω s s := by
        rw [mul_pow,mul_assoc]
        exact mul_le_mul_of_nonneg_left ((energy_cauchy d s).trans
          (mul_le_mul_of_nonneg_right (gradientEnergy_self_le_norm_sq _) hp.le)) (sq_nonneg _)
  change ‖testToL2 D Ω t‖ ≤ Real.sqrt P * C * ‖d‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hP₀,mul_assoc]
  rw [← toL2_coe]
  exact (norm_toL2_sq_le_gradientEnergy hP s).trans (mul_le_mul_of_nonneg_left he' hP₀)

theorem weak_maximum {M P : ℝ} (hP₀ : 0 ≤ P) (hP : HasTestPoincare D Ω P)
    (q : EnergyTest D univ) (hM : ∀ x, q x ≤ M) (w : H1Zero D Ω)
    (hw : ∀ t : EnergyTest D Ω, (∀ z, 0 ≤ t z) →
      gradientEnergy D Ω w (t : H1Zero D Ω) ≤ ⟪q.laplacianLp,testToL2 D Ω t⟫_ℝ) :
    ∀ᵐ x ∂g.volumeMeasure, q x + toL2 D Ω w x ≤ M := by
  obtain ⟨C,hC₀,hC⟩ := transition_deriv_bound
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe w)
  choose a ha using hu
  have hlim : Tendsto (fun i => (a i : H1Zero D Ω)) atTop (𝓝 w) := by
    simpa only [ha] using hu'
  let t (i : ℕ) := clipped q (a i) hM
  have ht : Tendsto (fun i => testToL2 D Ω (t i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim' := (hlim.sub_const w).norm.const_mul (Real.sqrt P * C)
    rw [sub_self,norm_zero,mul_zero] at hlim'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ => norm_nonneg _) fun i => truncation_bound hC₀ hC hP₀ hP q hM w hw (a i)
  have hp : Tendsto (fun i => testToL2 D Ω (a i)) atTop (𝓝 (toL2 D Ω w)) := by
    simpa only [Function.comp_def,toL2_coe] using
      (toL2 D Ω).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,ht'⟩ := (tendstoInMeasure_of_tendsto_Lp (ht.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  have he (i : ℕ) : (testToL2 D Ω (a i) : X → ℝ) =ᵐ[g.volumeMeasure] (a i : X → ℝ) :=
    (a i).memLp.coeFn_toLp
  have he' (i : ℕ) : (testToL2 D Ω (t i) : X → ℝ) =ᵐ[g.volumeMeasure] (t i : X → ℝ) :=
    (t i).memLp.coeFn_toLp
  filter_upwards [hs,ht',ae_all_iff.mpr he,ae_all_iff.mpr he',Lp.coeFn_zero ℝ 2 g.volumeMeasure]
    with x hx hx' hax htx hz
  simp only [Function.comp_apply,hax,htx,hz,Pi.zero_apply] at hx hx'
  have htend := ((clip_smooth M).continuous.continuousAt.tendsto.comp
    ((hx.comp hτ.tendsto_atTop).const_add (q x)))
  exact sub_nonpos.mp (Real.smoothTransition.zero_iff_nonpos.mp (tendsto_nhds_unique htend hx'))

end KahlerRigidity.Liu.ParallelComplexStructure.Division
