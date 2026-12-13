import CriticalMT.WeakCapacity

/-! # From excess energy to volume and pointwise bounds -/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.Weak
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {R : ℝ}
  {u : ComplexModel n → EReal} {v w : ComplexModel n → ℝ}


variable {m t d : ℝ} {u : ComplexModel n → EReal}

theorem tail_volume (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (ht : 0 < t) (hd : 0 < d) (hm : 0 < m) (hT : (tail hu t).toReal ≤ m*d) :
    (ballVolume (below u (t+2*d))).toReal ≤
      Real.exp (harmonicConstant n - (n:ℝ)*d / m ^ (1/(n:ℝ))) := by
  let S := below u (t+2*d)
  have hSB : S ⊆ complexUnitBall n := fun _ hx => hx.1
  have hs := below_open hu.1 (t+2*d)
  have htail : tail hu t ≤ ENNReal.ofReal d * ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_mul hd.le,mul_comm]
    exact (ENNReal.le_ofReal_iff_toReal_le
      ((tail_le hn hu ht).trans_lt (energy_lt_top hn hu)).ne (by positivity)).mpr hT
  apply (ENNReal.le_ofReal_iff_toReal_le
    ((ballVolume_le_one hn hSB).trans_lt ENNReal.one_lt_top).ne (Real.exp_pos _).le).mp
  rw [ballVolume_eq hs.measurableSet,hs.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  rw [← ballVolume_eq hK.measurableSet]
  have hKB := hKS.trans hSB
  have hcap : ballCapacity K ≤ ENNReal.ofReal (m/d^n) := by
    unfold ballCapacity
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun hb => ?_
    have ha := (capacity_le_tail hn hu ht hd hK hKS hv hb).trans htail
    rw [ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top] at ha
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hd n)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    exact (mul_comm _ _).trans_le ha
  apply (ENNReal.le_ofReal_iff_toReal_le
    ((ballVolume_le_one hn hKB).trans_lt ENNReal.one_lt_top).ne (Real.exp_pos _).le).mpr
  refine (volume_capacity hn hK hKB).trans ?_
  split_ifs with h0
  · exact (Real.exp_pos _).le
  have hp : 0 < paperCapacity K :=
    lt_of_le_of_ne (by unfold paperCapacity; positivity) (Ne.symm h0)
  have hbound : paperCapacity K ≤ (2*Real.pi)^n * (m/d^n) := by
    unfold paperCapacity
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hcap) (by positivity)
  have hroot := Real.rpow_le_rpow hp.le hbound (by positivity : (0:ℝ) ≤ 1/(n:ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity),Real.div_rpow hm.le (by positivity),
    one_div, Real.pow_rpow_inv_natCast (by positivity) hn.ne',
    Real.pow_rpow_inv_natCast hd.le hn.ne'] at hroot
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_left
  rw [one_div]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity) (by positivity) hroot)
  field_simp

theorem bounded_of_zero_tail (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u)
    (ht : 0 < t) (hz : (tail hu t).toReal = 0) :
    ∀ x ∈ complexUnitBall n, ((-(t+2) : ℝ) : EReal) ≤ u x := by
  intro x hx
  by_contra! h
  let S := below u (t+2*1)
  have hS : IsOpen S := below_open hu.1 _
  have hsx : x ∈ S := ⟨hx,by simpa using h⟩
  have hpos : 0 < (ballVolume S).toReal := by
    apply ENNReal.toReal_pos _
      ((ballVolume_le_one hn (show S ⊆ complexUnitBall n from fun _ h => h.1)).trans_lt ENNReal.one_lt_top).ne
    rw [ballVolume_eq hS.measurableSet]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (hS.measure_pos volume ⟨x,hsx⟩).ne'
  let L := max 1 (harmonicConstant n - Real.log (ballVolume S).toReal + 1)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r := (n:ℝ)/L
  have hr : 0 < r := by unfold r; positivity
  have hv := tail_volume hn hu ht zero_lt_one (pow_pos hr n) (by rw [hz]; positivity)
  rw [one_div, Real.pow_rpow_inv_natCast hr.le hn.ne', mul_one (n:ℝ),
    show (n:ℝ)/r = L by unfold r; field_simp] at hv
  have hlog := Real.log_le_log hpos hv
  rw [Real.log_exp] at hlog
  linarith [show harmonicConstant n - Real.log (ballVolume S).toReal + 1 ≤ L from le_max_right _ _]

end CriticalMT.Weak
