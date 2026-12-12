import CriticalMT.TruncationBounded
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The capacity envelope is a bounded potential supported in measure on K

A large quadratic potential gives the boundary barrier. On each open
neighborhood of the compact set, extend the envelope by zero outside the
neighborhood. The resulting obstacle has the original potential as its
envelope. Local comparison with zero excludes mass outside the closure.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace CriticalMT

open KEBall KEBall.BedfordTaylor KEBall.Cegrell
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)

variable {n : ℕ} {K : Set (ComplexModel n)} {p : ComplexModel n → ℝ}

private theorem compact_quadratic_barrier (hK : IsCompact K) (hKB : K ⊆ complexUnitBall n) :
    ∃ A > 0, ∀ x ∈ K, A * ballQuadratic n x ≤ -1 := by
  have hc : Continuous (fun x => -ballQuadratic n x) :=
    ((continuous_norm.pow 2).sub continuous_const).neg
  obtain ⟨η, hη, hηK⟩ := hK.exists_forall_le' hc.continuousOn
    (a := 0) (fun x hx => neg_pos.mpr (ballQuadratic_neg n (hKB hx)))
  refine ⟨η⁻¹, inv_pos.mpr hη, fun x hx => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hηK x hx) (inv_pos.mpr hη).le
  rw [inv_mul_cancel₀ hη.ne', mul_neg] at h
  linarith

private theorem ae_strictly_negative (hn : 0 < n)
    (hp : IsLocallyBoundedPshOn (complexUnitBall n) p)
    (hneg : ∀ x ∈ complexUnitBall n, p x ≤ 0) :
    ∀ᵐ x ∂topMeasure hp, x ∈ complexUnitBall n ∧ p x < 0 := by
  let B := complexUnitBall n
  have hzero : topMeasure hp {x ∈ B | p x = 0} = 0 := by
    have h : (topMeasure hp).restrict {x ∈ B | p x = 0} ≤
        topMeasure (locallyBoundedPsh_const (Ω := B) 0) :=
      (topMeasure_restrict_contact_le hp (locallyBoundedPsh_const 0) hneg).trans
        Measure.restrict_le_self
    rw [topMeasure_const hn] at h
    exact Measure.restrict_eq_zero.mp (le_antisymm h bot_le)
  have hdom : ∀ᵐ x ∂topMeasure hp, x ∈ B := ae_iff.mpr (topMeasure_compl hp)
  have hne : ∀ᵐ x ∂topMeasure hp, ¬(x ∈ B ∧ p x = 0) := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hdom, hne] with x hx hx'
  exact ⟨hx, lt_of_le_of_ne (hneg x hx) (fun h => hx' ⟨hx, h⟩)⟩

private theorem ae_mem_closure_of_neighborhood (hn : 0 < n)
    (hK : IsCompact K) (hKB : K ⊆ complexUnitBall n)
    (hp : IsLocallyBoundedPshOn (complexUnitBall n) p)
    (hb : ∀ x ∈ complexUnitBall n, -1 ≤ p x ∧ p x ≤ 0)
    (hKp : ∀ᵐ x ∂(volume : Measure (ComplexModel n)).restrict K, p x ≤ -1)
    (hgreat : ∀ v : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) v →
      (∀ x ∈ complexUnitBall n, v x ≤ 0) →
      (∀ᵐ x ∂(volume : Measure (ComplexModel n)).restrict K, v x ≤ -1) →
      ∀ x ∈ complexUnitBall n, v x ≤ p x)
    {U : Set (ComplexModel n)} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∀ᵐ x ∂topMeasure hp, x ∈ closure U := by
  let B := complexUnitBall n
  let f := U.indicator p
  have hpf (x) (hx : x ∈ B) : p x ≤ f x := by
    by_cases hxU : x ∈ U
    · exact (indicator_of_mem hxU p).ge
    · exact (hb x hx).2.trans_eq (indicator_of_notMem hxU p).symm
  have hf0 (x) (hx : x ∈ B) : f x ≤ 0 := by
    by_cases hxU : x ∈ U
    · exact (indicator_of_mem hxU p).trans_le (hb x hx).2
    · exact (indicator_of_notMem hxU p).le
  have hf : UpperSemicontinuousOn (fun x => (f x : EReal)) B := by
    intro x hx a ha
    by_cases hxU : x ∈ U
    · have h : (p x : EReal) < a := by simpa only [f, indicator_of_mem hxU] using ha
      filter_upwards [hp.1.upperSemicontinuousOn x hx a h,
        eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hxU)] with y hy hyU
      have hy' : f y = p y := indicator_of_mem (show y ∈ U from hyU) _
      rwa [hy']
    · have ha0 : ((0 : ℝ) : EReal) < a := by simpa only [f, indicator_of_notMem hxU] using ha
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (EReal.coe_le_coe_iff.mpr (hf0 y hy)).trans_lt ha0
  obtain ⟨v, hv, _, hvf, hvmax, hc⟩ := exists_local_contact_envelope hn hf
    (fun x hx => (hb x hx).1.trans (hpf x hx)) hf0
  have hvK : ∀ᵐ x ∂(volume : Measure (ComplexModel n)).restrict K, v x ≤ -1 := by
    filter_upwards [ae_restrict_mem hK.measurableSet, hKp] with x hx hx'
    exact (hvf x (hKB hx)).trans ((indicator_of_mem (hKU hx) p).trans_le hx')
  have hvp := hgreat v hv (fun x hx => (hvf x hx).trans (hf0 x hx)) hvK
  have hpv := hvmax p hp hpf
  have heq : EqOn p v B := fun x hx => (hpv x hx).antisymm (hvp x hx)
  let W : Opens (ComplexModel n) := ⟨(B : Set _) \ closure U, B.isOpen.sdiff isClosed_closure⟩
  have hW : W ≤ B := fun _ hx => hx.1
  have hzero := hc.le hW (locallyBoundedPsh_const 0)
    (fun x hx => (indicator_of_notMem (fun h => hx.2 (subset_closure h)) p).ge)
  rw [← topMeasure_congr hp hv heq] at hzero
  filter_upwards [hzero, ae_strictly_negative hn hp (fun x hx => (hb x hx).2)] with x hx hx'
  by_contra hxU
  exact (not_lt_of_ge (hx ⟨hx'.1, hxU⟩)) ((hvp x hx'.1).trans_lt hx'.2)

/-- A greatest nonpositive locally bounded PSH function bounded by −1
Lebesgue-a.e. on a compact set belongs to E₀, and its Monge–Ampère
measure is carried by that set. -/
theorem ae_capacity_envelope_properties (hn : 0 < n)
    (hK : IsCompact K) (hKB : K ⊆ complexUnitBall n)
    (hp : IsLocallyBoundedPshOn (complexUnitBall n) p)
    (hb : ∀ x ∈ complexUnitBall n, -1 ≤ p x ∧ p x ≤ 0)
    (hKp : ∀ᵐ x ∂(volume : Measure (ComplexModel n)).restrict K, p x ≤ -1)
    (hgreat : ∀ v : ComplexModel n → ℝ, IsLocallyBoundedPshOn (complexUnitBall n) v →
      (∀ x ∈ complexUnitBall n, v x ≤ 0) →
      (∀ᵐ x ∂(volume : Measure (ComplexModel n)).restrict K, v x ≤ -1) →
      ∀ x ∈ complexUnitBall n, v x ≤ p x) :
    IsE0 (complexUnitBall n) p ∧ (∀ᵐ x ∂topMeasure hp, x ∈ K) := by
  constructor
  · obtain ⟨A, hA, hbar⟩ := compact_quadratic_barrier hK hKB
    have hρ := (ballQuadratic_isE0 n).const_mul hA
    exact hρ.of_ge hn hp (fun x hx => (hb x hx).2)
      (hgreat _ hρ.locallyBoundedPsh (hρ.nonpositive_unitBall hn)
        ((ae_restrict_mem hK.measurableSet).mono hbar))
  · let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
    have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
    have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h (j : ℕ) : ∀ᵐ x ∂topMeasure hp, x ∈ closure (thickening (ε j) K) :=
      ae_mem_closure_of_neighborhood hn hK hKB hp hb hKp hgreat isOpen_thickening
        (self_subset_thickening (hε j) K)
    filter_upwards [ae_all_iff.mpr h] with x hx
    rw [← hK.isClosed.closure_eq]
    by_contra hxK
    obtain ⟨j, hj⟩ := (hlim.eventually
      (eventually_notMem_cthickening_of_infEDist_pos hxK)).exists
    exact hj (closure_thickening_subset_cthickening (ε j) K (hx j))

end CriticalMT
