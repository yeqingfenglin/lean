import KahlerRigidity.RichbergProfile

/-!
# The level equation for a finite smooth maximum

All scales may be different. The solution is characterized without a
choice of ordering. Inactive indices contribute zero, even when included
in a larger finite set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open Set Filter
open scoped ContDiff Topology

namespace KahlerRigidity.Richberg

variable {ι : Type*} [Fintype ι]
local notation "P" => (ι → ℝ)

def level (b : P) (u : P × ℝ) : ℝ := ∑ i, ramp (b i * (u.1 i - u.2))

def slopeWeight (b a : P) (t : ℝ) (i : ι) : ℝ :=
  expNegInvGlue (b i * (a i - t)) * b i

theorem level_smooth (b : P) : ContDiff ℝ ∞ (level b) := by
  apply ContDiff.sum
  intro i _
  exact ramp_smooth.comp (contDiff_const.mul
    (((ContinuousLinearMap.proj i : P →L[ℝ] ℝ).contDiff.comp contDiff_fst).sub contDiff_snd))

variable {b a : ι → ℝ} {t : ℝ}

omit [Fintype ι] in
theorem slopeWeight_nonneg (hb : ∀ i, 0 < b i) (a : P) (t : ℝ) (i : ι) :
    0 ≤ slopeWeight b a t i := mul_nonneg (expNegInvGlue.nonneg _) (hb i).le

theorem slopeWeight_sum_pos (hb : ∀ i, 0 < b i) (he : level b (a,t) = ramp 1) :
    0 < ∑ i, slopeWeight b a t i := by
  apply Finset.sum_pos' (fun i _ => slopeWeight_nonneg hb a t i)
  have hm : ∃ i, 0 < b i * (a i - t) := by
    by_contra! h
    have hz : level b (a,t) = 0 := Finset.sum_eq_zero fun i _ => ramp_of_nonpos (h i)
    exact (ramp_pos zero_lt_one).ne' (he.symm.trans hz)
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,Finset.mem_univ _,mul_pos (expNegInvGlue.pos_of_pos hi) (hb i)⟩

theorem level_support (b a c : P) (s t : ℝ)
    (ha : level b (a,s) = ramp 1) (hc : level b (c,t) = ramp 1) :
    (∑ i, slopeWeight b a s i * (c i - a i)) ≤
      (∑ i, slopeWeight b a s i) * (t - s) := by
  rw [← sub_nonpos, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h : level b (c,t) - level b (a,s) = 0 := by rw [ha,hc,sub_self]
  refine le_trans ?_ h.le
  unfold level
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (supporting_line _ _)
  simp only [slopeWeight]
  exact le_of_eq (by ring)

theorem level_unique (hb : ∀ i, 0 < b i) {s : ℝ}
    (hs : level b (a,s) = ramp 1) (ht : level b (a,t) = ramp 1) : s = t := by
  have hle {u v : ℝ} (hu : level b (a,u) = ramp 1) (hv : level b (a,v) = ramp 1) : u ≤ v := by
    have h := level_support b a a u v hu hv
    simp only [sub_self,mul_zero,Finset.sum_const_zero] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (slopeWeight_sum_pos hb hu))
  exact le_antisymm (hle hs ht) (hle ht hs)

theorem level_exists (hb : ∀ i, 0 < b i)
    (ha : ∀ i, a i ≤ t + 1) (hp : ∃ i, 1 < b i * (a i - t)) :
    ∃ s ∈ Icc t (t+1), level b (a,s) = ramp 1 := by
  have h₁ : ramp 1 ≤ level b (a,t) := by
    obtain ⟨i,hi⟩ := hp
    exact (ramp_lt zero_lt_one hi).le.trans
      (Finset.single_le_sum (f := fun j => ramp (b j * (a j - t)))
        (fun _ _ => ramp_nonneg _) (Finset.mem_univ i))
  have h₂ : level b (a,t+1) = 0 :=
    Finset.sum_eq_zero fun i _ => ramp_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (hb i).le (sub_nonpos.mpr (ha i)))
  have hc : Continuous (fun s => level b (a,s)) :=
    (level_smooth b).continuous.comp (continuous_const.prodMk continuous_id)
  exact intermediate_value_Icc' (le_add_of_nonneg_right zero_le_one) hc.continuousOn
    ⟨h₂.le.trans (ramp_nonneg _),h₁⟩

end KahlerRigidity.Richberg
