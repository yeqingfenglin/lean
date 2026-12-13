import CriticalMT.Hyperconvex
import CriticalMT.CapacitySharp

/-!
# Sharpness for strict sublevel sets

Use the almost-everywhere capacitary envelope of a compact counterexample.
A level slightly below one converts the obstacle to a strict sublevel set.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.FiniteMass
variable {n : ℕ} {w : ComplexModel n → ℝ}

theorem ball_hyperconvex (n : ℕ) : Hyperconvex (complexUnitBall n) := by
  let ψ (x : ComplexModel n) := min (ballQuadratic n x) 0
  have he (x) (hx : x ∈ complexUnitBall n) : ψ x = ballQuadratic n x :=
    min_eq_left (ballQuadratic_neg n hx).le
  refine ⟨ψ,⟨by unfold ψ ballQuadratic; fun_prop,?_,?_⟩,
    fun x hx => (he x hx).trans_lt (ballQuadratic_neg n hx), ?_⟩
  · intro x hx
    apply ((ballQuadratic_isE0 n).psh x hx).congr
    filter_upwards [(complexUnitBall n).isOpen.mem_nhds hx] with y hy
    rw [he y hy]
  · intro x hx
    obtain ⟨C,hC⟩ := (ballQuadratic_isE0 n).bounded
    exact ⟨_,hx,le_rfl,C,fun y hy => (congrArg abs (he y hy)).trans_le (hC y hy)⟩
  · intro x hx
    have hn : 1 ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
    exact min_eq_right (sub_nonneg.mpr (one_le_pow₀ hn))

theorem ball_mem (hw : IsE0 (complexUnitBall n) w) :
    IsF (complexUnitBall n) (fun x => (w x : EReal)) := by
  let m := topMeasure hw.locallyBoundedPsh univ
  refine ⟨⟨1,by exact Subset.rfl⟩,ball_hyperconvex n,hw.psh,
    (2 * Real.pi)^n * m.toReal,⟨⟨fun _ => w,fun _ => hw, fun _ _ _ _ _ => le_rfl,
      fun _ _ => tendsto_const_nhds,?_⟩⟩⟩
  intro j
  rw [mul_div_cancel_left₀ _ (by positivity),ENNReal.ofReal_toReal (show m ≠ ⊤ from hw.finiteMass.ne)]

theorem sublevel_sharp (hn : 0 < n) {c : ℝ} (hc : 2 * Real.pi * n < c) (C : ℝ) :
    ∃ (u : ComplexModel n → ℝ) (hu : IsE0 (complexUnitBall n) u),
      (∃ z ∈ complexUnitBall n, u z ≠ 0) ∧ ∃ s : ℝ, 0 < s ∧
      Real.exp (C - c*s / IsF.paperMass hn (ball_mem hu) ^ (1/(n:ℝ))) <
        (ballVolume {x ∈ complexUnitBall n | u x < -s}).toReal := by
  obtain ⟨d,hd,hdc⟩ := exists_between hc
  have hd₀ : 0 < d := lt_trans (by positivity) hd
  have hc₀ := hd₀.trans hdc
  let s := d/c
  have hs : 0 < s := div_pos hd₀ hc₀
  have hs' : s < 1 := (div_lt_one hc₀).mpr hdc
  obtain ⟨K,hK,hKB,_hcap,hlarge⟩ := volume_capacity_sharp hn hd C
  obtain ⟨p,hp,hb,hsub,hg⟩ := exists_ae_capacity_envelope hKB (by exact measure_ball_lt_top)
  obtain ⟨hp₀,hsupp⟩ := ae_capacity_envelope_properties hn hK hKB hp hb hsub hg
  have hm : topMeasure hp univ ≤ ballCapacity K := by
    refine le_trans ?_ (le_ballCapacity hp hb)
    exact (congrArg (fun μ : Measure (ComplexModel n) => μ univ)
      (Measure.restrict_eq_self_of_ae_mem hsupp).symm).le.trans_eq (Measure.restrict_apply_univ K)
  let S := {x ∈ complexUnitBall n | p x < -s}
  have hSB : S ⊆ complexUnitBall n := fun _ hx => hx.1
  have hv : volume K ≤ volume S := by
    have hmem : ∀ᵐ z ∂(volume : Measure (ComplexModel n)).restrict K, z ∈ S := by
      filter_upwards [ae_restrict_mem hK.measurableSet,hsub] with z hz hz'
      exact ⟨hKB hz, hz'.trans_lt (neg_lt_neg hs')⟩
    rw [← Measure.restrict_apply_univ (μ := volume) K,
      ← Measure.restrict_eq_self_of_ae_mem hmem, Measure.restrict_apply_univ]
    exact Measure.restrict_le_self _
  have hvol : (ballVolume K).toReal ≤ (ballVolume S).toReal := by
    apply ENNReal.toReal_mono ((ballVolume_le_one hn hSB).trans_lt ENNReal.one_lt_top).ne
    have hS : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have hi := hp₀.psh.upperSemicontinuousOn x hx.1 ((-s : ℝ) : EReal)
        (EReal.coe_lt_coe_iff.mpr hx.2)
      rw [(complexUnitBall n).isOpen.nhdsWithin_eq hx.1] at hi
      filter_upwards [(complexUnitBall n).isOpen.mem_nhds hx.1,hi] with z hz h
      exact ⟨hz,EReal.coe_lt_coe_iff.mp h⟩
    rw [ballVolume_eq hK.measurableSet,ballVolume_eq hS.measurableSet]
    exact mul_le_mul_right hv _
  have hne : ∃ x ∈ complexUnitBall n, p x ≠ 0 := by
    have hpos := ((Real.exp_pos _).trans hlarge).trans_le hvol
    have hh : S.Nonempty := by
      by_contra! he
      simp [he,ballVolume] at hpos
    obtain ⟨x,hx,hx'⟩ := hh
    exact ⟨x,hx,(hx'.trans (neg_lt_zero.mpr hs)).ne⟩
  have hmp : 0 < IsF.paperMass hn (ball_mem hp₀) :=
    mul_pos (by positivity) (IsF.mass_pos hn (ball_mem hp₀)
      (by obtain ⟨x,hx,hx'⟩ := hne; exact ⟨x,hx,by exact_mod_cast hx'⟩))
  have hle : IsF.paperMass hn (ball_mem hp₀) ≤ paperCapacity K := by
    rw [IsF.paperMass,IsF.MA_domain hn (ball_mem hp₀)]
    rw [← IsF.MA_mass hn (ball_mem hp₀), IsF.MA_eq_domainMA hn _ hp₀.isE1,
      domainMA_eq_topMeasure hn (r₀ := 1) (by exact Subset.rfl) hp₀]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ballCapacity_lt_top hn hK hKB).ne hm)
      (by positivity)
  refine ⟨p,hp₀,hne,s,hs,lt_of_le_of_lt ?_ (hlarge.trans_le hvol)⟩
  rw [show c*s = d by unfold s; field_simp]
  exact Real.exp_le_exp.mpr (sub_le_sub_left (div_le_div_of_nonneg_left hd₀.le
    (by positivity) (Real.rpow_le_rpow hmp.le hle (by positivity))) _)

end CriticalMT.FiniteMass
