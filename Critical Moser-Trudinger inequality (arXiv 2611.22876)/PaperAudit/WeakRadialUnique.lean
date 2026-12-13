import WeakBase

/-! # Uniqueness from the central value on the disc

The comparison uses only smooth approximants. On a disc where the absolute
maximum of the radial difference occurs on the boundary, a quadratic
barrier bounds this maximum in terms of any inner zero. We propagate the
zeros in finitely many steps in the squared radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open KEBall InnerProductSpace Metric Set
open scoped ContDiff Laplacian

namespace PaperAudit

private theorem strict_max_on_circle {f : E 1 → ℝ} {y : E 1} {s : ℝ}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ z ∈ ball (0 : E 1) s, 0 < Δ f z)
    (hy : ‖y‖ ≤ s) : ∃ z, ‖z‖ = s ∧ f y ≤ f z := by
  have hy' : y ∈ closedBall (0 : E 1) s := mem_closedBall_zero_iff.mpr hy
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0 : E 1) s).exists_isMaxOn
    ⟨y,hy'⟩ hf.continuous.continuousOn
  refine ⟨z, (mem_closedBall_zero_iff.mp hz).eq_or_lt.resolve_right ?_, hm hy'⟩
  intro h
  have hb : z ∈ ball (0 : E 1) s := mem_ball_zero_iff.mpr h
  have hl : IsLocalMax f z := hm.localize.isLocalMax
    (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)
  exact (hd z hb).not_ge (Disc.laplacian_le_at_max hf hl)

variable {w : E 1 → ℝ} {K : ℝ}

private theorem radial_step (hK : 0 < K)
    (hr : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → w x = w y)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ p : E 1 → ℝ, ContDiff ℝ ∞ p ∧
      (∀ x ∈ closedUnitBall 1, |p x - w x| ≤ ε) ∧
      ∀ x ∈ unitBall 1, |Δ p x| ≤ K * |w x| + ε)
    {x y : E 1} (hx : ‖x‖ ≤ 1) (hm : ∀ z : E 1, ‖z‖ ≤ ‖x‖ → |w z| ≤ |w x|)
    (hy : ‖y‖ ≤ ‖x‖) (hw : w y = 0) (hs : K * (‖x‖ ^ 2 - ‖y‖ ^ 2) ≤ 1) :
    w x = 0 := by
  by_contra hne
  have hM := abs_pos.mpr hne
  let ε := |w x| / 8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨p,hp,hc,hd⟩ := ha ε hε
  obtain ⟨σ,hσ,hsg⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * w x = |w x| := by
    rcases le_total 0 (w x) with h | h
    · exact ⟨1, abs_one, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp, by simp [abs_of_nonpos h]⟩
  let C := K * |w x| / 4 + ε
  let q := fun z : E 1 => ‖z‖ ^ 2 - 1
  let f := C • q - σ • p
  have hq : ContDiff ℝ ∞ q := (contDiff_norm_sq ℝ).sub contDiff_const
  have hCq : ContDiff ℝ ∞ (C • q) := hq.const_smul C
  have hσp : ContDiff ℝ ∞ (σ • p) := hp.const_smul σ
  have h2 : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hf (z : E 1) (hz : z ∈ ball (0 : E 1) ‖x‖) : 0 < Δ f z := by
    have hzx := mem_ball_zero_iff.mp hz
    have hb : z ∈ unitBall 1 := mem_ball_zero_iff.mpr (hzx.trans_le hx)
    have hu : σ * Δ p z ≤ K * |w x| + ε := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul]
      exact (hd z hb).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hm z hzx.le) hK.le) _)
    unfold f
    rw [(hCq.of_le h2).contDiffAt.laplacian_sub (hσp.of_le h2).contDiffAt,
      laplacian_smul C (hq.of_le h2).contDiffAt, laplacian_smul σ (hp.of_le h2).contDiffAt,
      smul_eq_mul, smul_eq_mul, show Δ q z = 4 from BrezisMerle.laplacian_disc_quadratic z]
    unfold C
    linarith only [hu, hε]
  obtain ⟨z,hz,hmax⟩ := strict_max_on_circle (hCq.sub hσp) hf hy
  have hzB : z ∈ closedUnitBall 1 := mem_closedBall_zero_iff.mpr (hz.trans_le hx)
  have hzw := hr z hzB x (mem_closedBall_zero_iff.mpr hx) hz
  have herr (t : E 1) (ht : t ∈ closedUnitBall 1) : |σ * (p t - w t)| ≤ ε := by
    rw [abs_mul,hσ,one_mul]
    exact hc t ht
  have h₁ := (abs_le.mp (herr y (mem_closedBall_zero_iff.mpr (hy.trans hx)))).2
  have h₂ := (abs_le.mp (herr z hzB)).1
  rw [hw] at h₁
  rw [hzw] at h₂
  change C * (‖y‖^2 - 1) - σ * p y ≤ C * (‖z‖^2 - 1) - σ * p z at hmax
  rw [hz] at hmax
  have hbound : |w x| ≤ C * (‖x‖^2 - ‖y‖^2) + 2 * ε := by
    linarith only [hmax,h₁,h₂,hsg]
  have hsmall : ‖x‖^2 - ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg x, sq_nonneg ‖y‖]
  have haux := mul_le_mul_of_nonneg_left hsmall hε.le
  unfold C at hbound
  unfold ε at hbound haux
  linarith only [hM,hbound,haux,mul_le_mul_of_nonneg_left hs hM.le]

theorem radial_zero (hK : 0 < K) (hc : Continuous w) (h0 : w 0 = 0)
    (hr : ∀ x ∈ closedUnitBall 1, ∀ y ∈ closedUnitBall 1, ‖x‖ = ‖y‖ → w x = w y)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ p : E 1 → ℝ, ContDiff ℝ ∞ p ∧
      (∀ x ∈ closedUnitBall 1, |p x - w x| ≤ ε) ∧
      ∀ x ∈ unitBall 1, |Δ p x| ≤ K * |w x| + ε) :
    ∀ x ∈ closedUnitBall 1, w x = 0 := by
  have hprop (n : ℕ) : ∀ x : E 1, ‖x‖ ≤ 1 → K * ‖x‖^2 ≤ (n : ℝ) → w x = 0 := by
    induction n with
    | zero =>
      intro x _ hx
      have he : x = 0 := by
        by_contra hne
        have h := mul_pos hK (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
        exact h.not_ge (by simpa using hx)
      exact he.symm ▸ h0
    | succ n ih =>
      intro x hx hn
      rw [Nat.cast_succ] at hn
      have hxx : x ∈ closedBall (0 : E 1) ‖x‖ := mem_closedBall_zero_iff.mpr le_rfl
      obtain ⟨z,hz,hm⟩ := (isCompact_closedBall (0 : E 1) ‖x‖).exists_isMaxOn
        ⟨x,hxx⟩ hc.abs.continuousOn
      have hzx := mem_closedBall_zero_iff.mp hz
      have hzb := hzx.trans hx
      have hwz : w z = 0 := by
        by_cases hle : K * ‖z‖^2 ≤ (n : ℝ)
        · exact ih z hzb hle
        obtain ⟨y,hy⟩ := exists_norm_eq (E 1) (Real.sqrt_nonneg ((n : ℝ) / K))
        have he : K * ‖y‖^2 = (n : ℝ) := by
          rw [hy, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hK.ne']
        have hyz : ‖y‖ ≤ ‖z‖ := by
          have hl : ‖y‖^2 ≤ ‖z‖^2 := (mul_le_mul_iff_right₀ hK).mp (by linarith)
          nlinarith [norm_nonneg z]
        refine radial_step hK hr ha hzb (fun t ht =>
          hm (mem_closedBall_zero_iff.mpr (ht.trans hzx))) hyz
            (ih y (hyz.trans hzb) he.le) ?_
        have hz' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzx 2) hK.le
        linarith only [hz',hn,he]
      have hmax : |w x| ≤ |w z| := hm hxx
      rwa [hwz, abs_zero, abs_nonpos_iff] at hmax
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (K * ‖x‖^2)
  exact hprop n x (mem_closedBall_zero_iff.mp hx) hn.le

end PaperAudit

#print axioms PaperAudit.radial_zero
