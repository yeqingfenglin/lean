import WeakSlide

/-! Reflection symmetry for continuous solutions obtained by simultaneous
uniform approximation of the potential and the right hand side. The local
comparison leaves a positive error margin at each strictly positive plane. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open KEBall Filter InnerProductSpace Metric Set
open scoped ContDiff Laplacian Topology RealInnerProductSpace

namespace PaperAudit
namespace Disc

variable {e : E 1} {t μ : ℝ} {u : E 1 → ℝ}

theorem ApproxEquation.good_limit (hu : ApproxEquation μ u)
    (ht : t ∈ closure {s | Good u e s}) : Good u e t := by
  intro x hx hd
  rcases hd.eq_or_lt with h | h
  · simp [mirror, ← h]
  by_contra! hbad
  have hh : Continuous (fun s => height e s x) := continuous_const.sub continuous_id
  have hm : Continuous (fun s => mirror e s x) :=
    continuous_const.sub ((continuous_const.mul hh).smul continuous_const)
  have hf : ∀ᶠ s in 𝓝 t, 0 < height e s x ∧ u x < u (mirror e s x) :=
    Filter.Eventually.and ((isOpen_lt continuous_const hh).mem_nhds h)
      ((isOpen_lt continuous_const (hu.cont.comp hm)).mem_nhds hbad)
  obtain ⟨s, hs, hd', hbad'⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually hf).exists
  exact hbad'.not_ge (hs x hx hd'.le)

theorem ApproxEquation.good_near (hu : ApproxEquation μ u) (he : ‖e‖ = 1)
    (ht : 0 < t) (hg : Good u e t) : ∀ᶠ s in 𝓝 t, Good u e s := by
  have hh : Continuous (fun z : ℝ × E 1 => height e z.1 z.2) :=
    (continuous_const.inner continuous_snd).sub continuous_fst
  have hm : Continuous (fun z : ℝ × E 1 => mirror e z.1 z.2) :=
    continuous_snd.sub ((continuous_const.mul hh).smul continuous_const)
  have hf : Continuous (fun z : ℝ × E 1 => defect μ u e z.1 z.2) :=
    (continuous_const.mul (hu.cont.comp continuous_snd).neg.rexp).sub
      (continuous_const.mul (hu.cont.comp hm).neg.rexp)
  have hc : ∀ᶠ s in 𝓝 t, ∀ x ∈ closedUnitBall 1,
      0 ≤ height e s x → defect μ u e s x < μ * s := by
    apply (isCompact_closedBall (0 : E 1) 1).eventually_forall_of_forall_eventually
    intro x hx
    by_cases hd : 0 ≤ height e t x
    · have hμ := hu.positive
      have hn : defect μ u e t x ≤ 0 := sub_nonpos.mpr
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hg x hx hd))) (by positivity))
      have hlt : defect μ u e t x < μ * t := hn.trans_lt (by positivity)
      have hev : ∀ᶠ z : ℝ × E 1 in 𝓝 (t,x), defect μ u e z.1 z.2 < μ * z.1 :=
        (isOpen_lt hf (continuous_const.mul continuous_fst)).mem_nhds hlt
      exact hev.mono fun _ h _ => h
    · have hev : ∀ᶠ z : ℝ × E 1 in 𝓝 (t,x), height e z.1 z.2 < 0 :=
        (isOpen_lt hh continuous_const).mem_nhds (lt_of_not_ge hd)
      exact hev.mono fun _ h h' => False.elim (h.not_ge h')
  filter_upwards [hc, Ioi_mem_nhds ht] with s hs hpos
  exact hu.compare he hpos hs

theorem ApproxEquation.good_zero (hu : ApproxEquation μ u) (he : ‖e‖ = 1) : Good u e 0 := by
  let S := {s : ℝ | 0 < s ∧ Good u e s}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    exact inter_mem (Ioi_mem_nhds ht.1) (hu.good_near he ht.1 ht.2)
  have h2 : Good u e 2 := by
    intro x hx hd
    have hi := real_inner_le_norm e x
    rw [he, one_mul] at hi
    unfold height at hd
    linarith [mem_closedBall_zero_iff.mp hx]
  have hs : S ⊆ {t | Good u e t} := fun _ ht => ht.2
  have hs' : Ioi (0 : ℝ) ⊆ S := by
    apply isPreconnected_Ioi.subset_of_closure_inter_subset ho
    · exact ⟨2, by norm_num, by norm_num, h2⟩
    · exact fun _ ht => ⟨ht.2, hu.good_limit (closure_mono hs ht.1)⟩
  apply hu.good_limit
  apply closure_mono (hs'.trans hs)
  rw [closure_Ioi]
  exact mem_Ici.mpr (le_refl (0 : ℝ))

theorem ApproxEquation.radial_le (hu : ApproxEquation μ u) {x y : E 1} (hx : x ∈ closedUnitBall 1)
    (h : ‖x‖ = ‖y‖) : u y ≤ u x := by
  by_cases hh : x = y
  · exact hh ▸ le_rfl
  let e := ‖x - y‖⁻¹ • (x - y)
  have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hh)
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  have hd : 0 ≤ height e 0 x := by
    have hi := real_inner_le_norm y x
    rw [← h] at hi
    rw [height, sub_zero, show e = _ from rfl, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq]
    exact mul_nonneg (by positivity) (by nlinarith)
  have hm : mirror e 0 x = y := by
    have hspan : Submodule.span ℝ {e} = Submodule.span ℝ {x - y} :=
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hne)) _
    rw [mirror_affine he, mul_zero, zero_smul, zero_add]
    exact (congrArg (fun K : Submodule ℝ (E 1) => Kᗮ.reflection x) hspan).trans
      (Submodule.reflection_sub h)
  simpa only [hm] using hu.good_zero he x hx hd


/-- Every continuous solution with the stated uniform approximation property
is radial on the closed disc. -/
theorem ApproxEquation.radial (hu : ApproxEquation μ u) :
    ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → u x = u y :=
  fun _ hx _ hy h => le_antisymm (hu.radial_le hy h.symm) (hu.radial_le hx h)

end Disc
end PaperAudit

#print axioms PaperAudit.Disc.ApproxEquation.radial
