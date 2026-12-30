import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The equality case for an approximate heat frequency

Write the normalized heat average as A and its logarithmic derivative
as B. Localization errors in both differential inequalities are bounded
by the derivative of an auxiliary function T with arbitrarily small
oscillation on each compact time slab. A fixed positive increase in B
would force A to be unbounded at zero or at infinity. This formulation
avoids interchanging two derivatives with integration over a noncompact
manifold.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

/-- On one positive time slab, both errors have a common primitive. -/
def FrequencyEstimate (u v δ C ε a b : ℝ) (A B T : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, |A t| ≤ C ∧ |T t| ≤ ε ∧
    ∃ da db dt : ℝ, HasDerivAt A da t ∧ HasDerivAt B db t ∧ HasDerivAt T dt t ∧
      |da - B t / t| ≤ dt ∧ 0 ≤ db + dt ∧ (t ∈ Icc u v → δ ≤ db + dt)

private theorem interval_mono {a b : ℝ} {F : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt F d t ∧ 0 ≤ d) :
    MonotoneOn F (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t ht
    obtain ⟨_,hd,_⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,hd,_⟩ := h t (interior_subset ht)
    exact hd.differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨_,hd,hn⟩ := h t (interior_subset ht)
  rwa [hd.deriv]

private theorem interval_bound {a b : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt F d t ∧ 0 ≤ d) : F a ≤ F b :=
  interval_mono h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Positive dissipation on a fixed interval is impossible when the
normalized average is bounded independently of the time slab and the
cutoff can be chosen with arbitrarily small errors on that slab. -/
theorem no_positive_dissipation {u v δ C : ℝ} (hu : 0 < u) (huv : u < v)
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ a b : ℝ, 0 < a → a < u → v < b → ∀ ε : ℝ, 0 < ε →
      ∃ A B T, FrequencyEstimate u v δ C ε a b A B T) : False := by
  let ε := δ * (v-u) / 8
  have hε : 0 < ε := by unfold ε; have := sub_pos.mpr huv; positivity
  let L := (2*C + 3*ε)/ε
  have hL : 0 < L := by unfold L; positivity
  have hL' : ε * L = 2*C + 3*ε := mul_div_cancel₀ _ hε.ne'
  have he : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  let a := u / Real.exp L
  let b := v * Real.exp L
  have hv := hu.trans huv
  have ha : 0 < a := by unfold a; positivity
  have hau : a < u := div_lt_self hu he
  have hvb : v < b := lt_mul_of_one_lt_right hv he
  have h₁ : Real.log u - Real.log a = L := by
    rw [show a = u / Real.exp L by rfl, Real.log_div hu.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  have h₂ : Real.log b - Real.log v = L := by
    rw [show b = v * Real.exp L by rfl, Real.log_mul hv.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  obtain ⟨A,B,T,hAT⟩ := h a b ha hau hvb ε hε
  have hu' : u ∈ Icc a b := ⟨hau.le,(huv.trans hvb).le⟩
  have hv' : v ∈ Icc a b := ⟨(hau.trans huv).le,hvb.le⟩
  have hab := hau.trans (huv.trans hvb)
  have hm : MonotoneOn (fun t => B t + T t) (Icc a b) := by
    apply interval_mono
    intro t ht
    obtain ⟨_,_,_,_,_,_,hd,hd',_,hg,_⟩ := hAT t ht
    exact ⟨_,hd.add hd',hg⟩
  have hgap : B u + T u - δ*u ≤ B v + T v - δ*v := by
    refine interval_bound (F:=fun t => B t + T t - δ*t) huv.le ?_
    intro t ht
    obtain ⟨_,_,_,_,_,_,hd,hd',_,_,hg⟩ := hAT t ⟨hau.le.trans ht.1,ht.2.trans hvb.le⟩
    exact ⟨_,(hd.add hd').sub ((hasDerivAt_id t).const_mul δ), by simpa using hg ht⟩
  have hleft : -2*ε < B u + T u := by
    by_contra! hle
    have hh := interval_bound (F:=fun t => T t - A t - ε * Real.log t) hau.le (by
      intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.trans hu'.2⟩
      obtain ⟨_,hT,da,db,dt,hd,_,hd',hg,_⟩ := hAT t ht'
      have ht₀ := ha.trans_le ht.1
      have ht₁ : B t ≤ -ε := by
        have hi : B t + T t ≤ B u + T u := hm ht' hu' ht.2
        linarith [(abs_le.mp hT).1]
      refine ⟨_,(hd'.sub hd).sub ((Real.hasDerivAt_log ht₀.ne').const_mul ε),?_⟩
      have hD := div_le_div_of_nonneg_right ht₁ ht₀.le
      rw [neg_div,div_eq_mul_inv ε] at hD
      linarith [(abs_le.mp hg).2])
    have hl : ε * Real.log u - ε * Real.log a = 2*C + 3*ε := by
      rw [← mul_sub,h₁,hL']
    obtain ⟨hAu,hTu,_⟩ := hAT _ hu'
    obtain ⟨hAa,hTa,_⟩ := hAT _ (left_mem_Icc.mpr hab.le)
    linarith [(abs_le.mp hAu).1,(abs_le.mp hTu).2,(abs_le.mp hAa).2,(abs_le.mp hTa).1]
  have hright : 2*ε ≤ B v + T v := by
    have heq : 8*ε = δ*v - δ*u := by unfold ε; ring
    linarith
  have hh := interval_bound (F:=fun t => T t + A t - ε * Real.log t) hvb.le (by
    intro t ht
    have ht' : t ∈ Icc a b := ⟨hv'.1.trans ht.1,ht.2⟩
    obtain ⟨_,hT,da,db,dt,hd,_,hd',hg,_⟩ := hAT t ht'
    have ht₀ := hv.trans_le ht.1
    have ht₁ : ε ≤ B t := by
      have hi : B v + T v ≤ B t + T t := hm hv' ht' ht.1
      linarith [(abs_le.mp hT).2]
    refine ⟨_,(hd'.add hd).sub ((Real.hasDerivAt_log ht₀.ne').const_mul ε),?_⟩
    have hD := div_le_div_of_nonneg_right ht₁ ht₀.le
    rw [div_eq_mul_inv ε] at hD
    linarith [(abs_le.mp hg).1])
  have hl : ε * Real.log b - ε * Real.log v = 2*C + 3*ε := by rw [← mul_sub,h₂,hL']
  obtain ⟨hAv,hTv,_⟩ := hAT _ hv'
  obtain ⟨hAb,hTb,_⟩ := hAT _ (right_mem_Icc.mpr hab.le)
  linarith [(abs_le.mp hAv).1,(abs_le.mp hTv).1,(abs_le.mp hAb).2,(abs_le.mp hTb).2]

end KahlerRigidity.ExtremalSplit
