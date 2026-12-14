import KahlerRigidity.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The annular form of the three-circle theorem and the order estimate -/

noncomputable section
namespace KahlerRigidity
open Filter
open scoped Topology

variable {Y : Type*} [MetricSpace Y] {A : Subalgebra ℂ (Y → ℂ)} {p : Y}

/-- Hadamard's comparison with affine functions of log radius, written
multiplicatively so that no convention for the logarithm of zero is needed. -/
def ThreeCircle (p : Y) (A : Subalgebra ℂ (Y → ℂ)) : Prop :=
  ∀ f ∈ A, ∀ a b r R : ℝ, 0 < a → 0 < r → r < R →
    (∀ y, dist p y = r → ‖f y‖ ≤ a * r ^ b) →
    (∀ y, dist p y = R → ‖f y‖ ≤ a * R ^ b) →
    ∀ y, r ≤ dist p y → dist p y ≤ R → ‖f y‖ ≤ a * dist p y ^ b

/-- A function vanishing to order k at the centre cannot have an admissible
growth exponent strictly smaller than k unless it vanishes identically. -/
theorem ThreeCircle.order_le {f : A} (h : ThreeCircle p A) (hne : f ≠ 0)
    {t : ℝ} (ht : t ∈ exponents p f.val) {k : ℕ}
    (hk : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 p, ‖f.val y‖ ≤ M * dist p y ^ k) :
    (k : ℝ) ≤ t := by
  obtain ⟨ht, C, hC, hglobal⟩ := ht
  obtain ⟨M, hM, hlocal⟩ := hk
  by_contra! hkt
  obtain ⟨b, htb, hbk⟩ := exists_between hkt
  have hk0 : k ≠ 0 := Nat.cast_ne_zero.mp (ht.trans_lt hkt).ne'
  apply hne
  apply Subtype.ext
  funext x
  change f.val x = 0
  by_cases hpx : p = x
  · subst x
    have h0 := hlocal.self_of_nhds
    simpa [hk0] using h0
  have hx := dist_pos.mpr hpx
  by_contra hf
  have hx' : 0 < ‖f.val x‖ := norm_pos_iff.mpr hf
  let a := ‖f.val x‖ / dist p x ^ b / 2
  have ha : 0 < a := by unfold a; positivity
  have hsmall : Tendsto (fun r : ℝ => M * r ^ ((k : ℝ) - b)) (𝓝[>] 0) (𝓝 0) := by
    have hh := Real.continuousAt_rpow_const 0 ((k : ℝ) - b) (.inr (sub_nonneg.mpr hbk.le))
    simpa [Real.zero_rpow (sub_pos.mpr hbk).ne'] using
      (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul M
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hlocal
  obtain ⟨r,hr,hrδ,hrx,hrb⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hx)).and
    (hsmall.eventually (gt_mem_nhds ha))))).exists
  change 0 < r at hr
  have hlarge : Tendsto (fun R : ℝ => (C * 2 ^ t) * R ^ (t - b)) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr htb)).const_mul (C * 2 ^ t)
  obtain ⟨R,hR,hxR,hRb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_gt_atTop (dist p x)).and (hlarge.eventually (gt_mem_nhds ha)))).exists
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hl (y : Y) (hy : dist p y = r) : ‖f.val y‖ ≤ a * r ^ b := by
    have hu := hδ' (y := y) (by rw [dist_comm, hy]; exact hrδ)
    rw [hy] at hu
    refine hu.trans ?_
    rw [Real.rpow_sub hr, Real.rpow_natCast, ← mul_div_assoc] at hrb
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hr b)).mp hrb).le
  have hu (y : Y) (hy : dist p y = R) : ‖f.val y‖ ≤ a * R ^ b := by
    refine (hglobal y).trans ?_
    rw [hy]
    calc
      _ ≤ C * (2 * R) ^ t :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ht) hC
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR'.le, ← mul_assoc]
        rw [Real.rpow_sub hR', ← mul_div_assoc] at hRb
        exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hR' b)).mp hRb).le
  have hf' := h _ f.property a b r R ha hr (hrx.trans hxR) hl hu x hrx.le hxR.le
  have := (div_le_iff₀ (Real.rpow_pos_of_pos hx b)).mpr hf'
  have : 0 < ‖f.val x‖ / dist p x ^ b := by positivity
  unfold a at *
  linarith

end KahlerRigidity
