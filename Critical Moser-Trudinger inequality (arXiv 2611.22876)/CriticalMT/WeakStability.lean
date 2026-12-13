import CriticalMT.WeakVolume
import CriticalMT.WeakAddition
import CriticalMT.Extinction

/-!
# Stability against continuous test potentials

A measure with bounded density controls the capacity of the set on
which its potential falls below a continuous PSH test. The resulting
estimate upgrades small exceptional mass to pointwise comparison.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.Weak
variable {n : ℕ} {u v w : ComplexModel n → ℝ} {t d m : ℝ}

def gapSet (u v : ComplexModel n → ℝ) (t : ℝ) :=
  {x ∈ complexUnitBall n | u x < v x - t}

theorem gap_open (hu : IsE0 (complexUnitBall n) u) (hc : Continuous v) (t : ℝ) :
    IsOpen (gapSet u v t) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨r,h1,h2⟩ := exists_between hx.2
  have hi := hu.psh.upperSemicontinuousOn x hx.1 (r:EReal) (EReal.coe_lt_coe_iff.mpr h1)
  rw [(complexUnitBall n).isOpen.nhdsWithin_eq hx.1] at hi
  filter_upwards [(complexUnitBall n).isOpen.mem_nhds hx.1,hi,
    ((hc.sub continuous_const).continuousAt (x := x)).eventually (lt_mem_nhds h2)] with y hy hy' hy''
  exact ⟨hy,(EReal.coe_lt_coe_iff.mp hy').trans hy''⟩

private theorem capacity_gap (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    (hv : IsE0 (complexUnitBall n) v) {K : Set (ComplexModel n)} (_ : IsCompact K)
    (hK : K ⊆ gapSet u v (t+2*d)) (ht : 0 < t) (hd : 0 < d)
    (hw : IsLocallyBoundedPshOn (complexUnitBall n) w)
    (hb : ∀ x ∈ complexUnitBall n, -1 ≤ w x ∧ w x ≤ 0) :
    ENNReal.ofReal (d^n) * topMeasure hw K ≤ topMeasure hu.locallyBoundedPsh (gapSet u v t) := by
  obtain ⟨h,hadd⟩ := add_ge hn (locallyBoundedPsh_const_mul hw hd) hv.locallyBoundedPsh
  let q (x) := d*w x + v x + -t
  let hq := locallyBoundedPsh_add_const h (-t)
  let S := {x ∈ complexUnitBall n | u x < q x}
  have hsub : K ⊆ S := by
    intro x hx
    obtain ⟨hx',hl⟩ := hK hx
    exact ⟨hx',by unfold q; nlinarith [(hb x hx').1]⟩
  have hm : S ⊆ gapSet u v t := by
    rintro x ⟨hx,hl⟩
    unfold q at hl
    exact ⟨hx,by linarith [mul_nonpos_of_nonneg_of_nonpos hd.le (hb x hx).2]⟩
  have hcmp : topMeasure hq S ≤ topMeasure hu.locallyBoundedPsh S := by
    apply topMeasure_comparison hu.locallyBoundedPsh hq hu.finiteMass
    intro ε hε
    obtain ⟨L,hL,hLB,hnear⟩ := hu.exists_compact_sublevel (isCompact_closure_complexUnitBall n) hε
    refine ⟨L,hL,hLB,fun x hx => ?_⟩
    linarith [hnear x hx,hv.nonpositive_unitBall hn x hx.1,
      mul_nonpos_of_nonneg_of_nonpos hd.le (hb x hx.1).2]
  refine le_trans ?_ ((measure_mono hsub).trans (hcmp.trans (measure_mono hm)))
  rw [show topMeasure hq = topMeasure h from topMeasure_add_const h _]
  exact le_trans (by rw [topMeasure_const_mul hw hd,Measure.smul_apply,smul_eq_mul]) (hadd K)

theorem gap_volume (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    (hv : IsE0 (complexUnitBall n) v) (hc : Continuous v)
    (ht : 0 < t) (hd : 0 < d) (hm : 0 < m)
    (hT : (topMeasure hu.locallyBoundedPsh (gapSet u v t)).toReal ≤ m) :
    (ballVolume (gapSet u v (t+2*d))).toReal ≤
      Real.exp (harmonicConstant n - (n:ℝ)*d / m ^ (1/(n:ℝ))) := by
  let S := gapSet u v (t+2*d)
  have hSB : S ⊆ complexUnitBall n := fun _ hx => hx.1
  have hs := gap_open hu hc (t+2*d)
  have htail : topMeasure hu.locallyBoundedPsh (gapSet u v t) ≤ ENNReal.ofReal m :=
    (ENNReal.le_ofReal_iff_toReal_le
      ((measure_mono (subset_univ _)).trans_lt hu.finiteMass).ne hm.le).mpr hT
  apply (ENNReal.le_ofReal_iff_toReal_le
    ((ballVolume_le_one hn hSB).trans_lt ENNReal.one_lt_top).ne (Real.exp_pos _).le).mp
  rw [ballVolume_eq hs.measurableSet,hs.measure_eq_iSup_isCompact]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun K => iSup_le fun hKS => iSup_le fun hK => ?_
  rw [← ballVolume_eq hK.measurableSet]
  have hKB := hKS.trans hSB
  have hcap : ballCapacity K ≤ ENNReal.ofReal (m/d^n) := by
    unfold ballCapacity
    refine iSup_le fun w => iSup_le fun hw => iSup_le fun hb => ?_
    have ha := (capacity_gap hn hu hv hK hKS ht hd hw hb).trans htail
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


theorem stability (hn : 0 < n) (hu : IsE0 (complexUnitBall n) u)
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ S : Set (ComplexModel n), S ⊆ complexUnitBall n → MeasurableSet S →
      (topMeasure hu.locallyBoundedPsh S).toReal ≤ C * (ballVolume S).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ComplexModel n → ℝ, IsE0 (complexUnitBall n) v →
      Continuous v → (topMeasure hu.locallyBoundedPsh (gapSet u v ε)).toReal ≤ δ →
        ∀ x ∈ complexUnitBall n, v x - 3*ε ≤ u x := by
  obtain ⟨δ,hd,h⟩ := uniform_extinction hn (H := harmonicConstant n) hC hε
  refine ⟨δ,hd,?_⟩
  intro v hv hc hstart x hx
  let A (t : ℝ) := (topMeasure hu.locallyBoundedPsh (gapSet u v t)).toReal
  have hanti : AntitoneOn A (Ioi 0) := by
    intro a _ b _ hab
    apply ENNReal.toReal_mono ((measure_mono (subset_univ _)).trans_lt hu.finiteMass).ne
    apply measure_mono
    exact fun y hy => ⟨hy.1,hy.2.trans_le (sub_le_sub_left hab _)⟩
  have hz : A (2*ε) = 0 := by
    apply h A (fun _ _ => ENNReal.toReal_nonneg) hanti _ hstart
    intro t d m ht hd' hm hT
    refine le_trans (hb _ (fun _ h => h.1) (gap_open hu hc _).measurableSet) ?_
    exact mul_le_mul_of_nonneg_left (gap_volume hn hu hv hc ht hd' hm hT) hC.le
  by_contra! hf
  let S := gapSet u v (2*ε+2*(ε/2))
  have hS : IsOpen S := gap_open hu hc _
  have hsx : x ∈ S := ⟨hx,by linarith⟩
  have hpos : 0 < (ballVolume S).toReal := by
    apply ENNReal.toReal_pos _
      ((ballVolume_le_one hn (show S ⊆ complexUnitBall n from fun _ h => h.1)).trans_lt ENNReal.one_lt_top).ne
    rw [ballVolume_eq hS.measurableSet]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (hS.measure_pos volume ⟨x,hsx⟩).ne'
  let L := max 1 (harmonicConstant n - Real.log (ballVolume S).toReal + 1)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let r := (n:ℝ)*(ε/2)/L
  have hr : 0 < r := by unfold r; positivity
  have hv' := gap_volume hn hu hv hc (t := 2*ε) (by positivity)
    (show 0 < ε/2 by positivity) (pow_pos hr n) (hz.le.trans (pow_pos hr n).le)
  rw [one_div, Real.pow_rpow_inv_natCast hr.le hn.ne',
    show (n:ℝ)*(ε/2)/r = L by unfold r; field_simp] at hv'
  have hlog := Real.log_le_log hpos hv'
  rw [Real.log_exp] at hlog
  linarith [show harmonicConstant n - Real.log (ballVolume S).toReal + 1 ≤ L from le_max_right _ _]

end CriticalMT.Weak
