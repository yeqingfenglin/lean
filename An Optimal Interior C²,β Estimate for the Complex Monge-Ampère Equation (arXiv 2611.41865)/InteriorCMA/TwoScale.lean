import InteriorCMA.Contact

/-!
# Two scales and a common contact argument

The matrix lemmas are explicit parameters here. They are discharged by
InteriorCMA.Matrix in the public statements. The comparison with the
larger scale works also when the density error has order two.
-/
set_option autoImplicit false
open Metric Set
open scoped ComplexOrder MatrixOrder

namespace InteriorCMA

/-- The choice of amplitude simultaneously controls the error at the
second scale, the quadratic penalty and the determinant deficit. -/
theorem amplitude {n : ℕ} {M K θ t h r δ β κ : ℝ}
    (hK : 0 < K) (hθ : 0 < θ) (ht : 0 < t) (hh : 0 < h) (hr : 0 < r)
    (hlarge : K * t^2 * h^(-δ) < M) (hsmall : M ≤ K * h^(2-δ))
    (hfit : h^(2-(n:ℝ)*δ) ≤ (θ*κ/(4*K))*r^2)
    (hβ : t^β * h^2 ≤ t^2) :
    ∃ A : ℝ, 0 < A ∧ A ≤ θ ∧ θ*t^β ≤ A ∧ A * (K * h^(2-δ)) = θ*M ∧
      2*M/r^2 ≤ (A/2) * (κ*h^(((n:ℝ)-1)*δ)) := by
  have hM : 0 < M := lt_trans (by positivity) hlarge
  let A := θ*M / (K * h^(2-δ))
  have hD : 0 < K * h^(2-δ) := by positivity
  refine ⟨A, by dsimp [A]; positivity,
    (div_le_iff₀ hD).mpr (mul_le_mul_of_nonneg_left hsmall hθ.le), ?_,
    div_mul_cancel₀ _ hD.ne', ?_⟩
  · apply (le_div_iff₀ hD).mpr
    have he : h^(2-δ) = h^2 * h^(-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_two]
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ
      (show 0 ≤ h^(-δ) by positivity)) (mul_nonneg hθ.le hK.le)
    linarith [mul_lt_mul_of_pos_left hlarge hθ]
  · have hf : 4*K*h^(2-(n:ℝ)*δ) ≤ θ*κ*r^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 4*K)] at hfit
      linarith
    have he : h^(2-δ) = h^(2-(n:ℝ)*δ) * h^(((n:ℝ)-1)*δ) := by
      rw [← Real.rpow_add hh]
      congr 1
      ring
    have hh' := mul_le_mul_of_nonneg_right hf
      (show 0 ≤ M*h^(((n:ℝ)-1)*δ) by positivity)
    unfold A
    rw [div_right_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hD, he]
    linarith

variable {n : ℕ} {E : Type*} [MetricSpace E] [ProperSpace E]
    {o : E} {u f : E → ℝ} {G : ℝ → E → ℝ} {H : ℝ → E → Herm n}
    {δ β K κ m θ C : ℝ}

/-- The contact estimate holds for any admissible pair of radii. -/
theorem two_scale
    (hn : 2 ≤ n) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 2) (hK : 0 < K)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 1 ≤ C)
    (data : ScaleEstimates n o u f G H δ β K κ m) (hc : LowerComparison o u f G H)
    (hmono : ∀ {T R : Herm n}, T.PosDef → R.PosSemidef → T.det.re ≤ (T+R).det.re)
    (htr : ∀ T L : Herm n, T.PosDef → L.PosDef → m ≤ T.det.re → m ≤ L.det.re →
      ∀ A : ℝ, 0 < A → A ≤ 1 →
      (T + (A/2) • L).det.re ≤ T.det.re + K*((n:ℝ)*2^(n-1)+θ⁻¹)*A →
      T.trace.re ≤ C * L.trace.re)
    {p : E} {r t h M : ℝ}
    (hr : 0 < r) (hsub : closedBall p r ⊆ ball o 1)
    (ht : 0 < t) (ht1 : t ≤ 1/2) (hh : 0 < h) (hh1 : h ≤ 1/2)
    (hfit : h^(2-(n:ℝ)*δ) ≤ (θ*κ/(4*K))*r^2)
    (hβ : t^β * h^2 ≤ t^2)
    (hMt : ∀ z ∈ closedBall p r, error u G t z ≤ M) :
    error u G t p ≤ θ*M + C*K*t^2*h^(-δ) := by
  have hsub' := hsub.trans ball_subset_closedBall
  have hp := mem_closedBall_self (x := p) hr.le
  have hpt := data.point t ht ht1 p (hsub' hp)
  have hM : 0 ≤ M := hpt.1.trans (hMt p hp)
  have hshort : K*t^2*h^(-δ) ≤ θ*M + C*K*t^2*h^(-δ) := by
    have hh' := mul_le_mul_of_nonneg_right hC (show 0 ≤ K*t^2*h^(-δ) by positivity)
    linarith [mul_nonneg hθ.le hM]
  rcases le_total h t with hht | hth
  · apply hpt.2.1.trans
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_two, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hh hht (neg_nonpos.mpr hδ)) (by positivity)).trans hshort
  let N := min M (K * t^(2-δ))
  have hN (z : E) (hz : z ∈ closedBall p r) : error u G t z ≤ N :=
    le_min (hMt z hz) (data.point t ht ht1 z (hsub' hz)).2.1
  rcases le_or_gt N (K*t^2*h^(-δ)) with hl | hl
  · exact (hN p hp).trans (hl.trans hshort)
  have hN' : N ≤ K * h^(2-δ) := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hth (sub_nonneg.mpr hδ2)) hK.le)
  obtain ⟨A,hA,hAθ,hAe,hAN,hAb⟩ := amplitude hK hθ ht hh hr hl hN' hfit hβ
  have hAh (z : E) (hz : z ∈ closedBall p r) : A * error u G h z ≤ θ*N :=
    (mul_le_mul_of_nonneg_left (data.point h hh hh1 z (hsub' hz)).2.1 hA.le).trans_eq hAN
  obtain ⟨x,hx,c,hpx,he,hf⟩ := exists_contact hr (lt_trans (by positivity) hl) hθ1
    ((data.cont t ht ht1).mono hsub') ((data.cont h hh hh1).mono hsub')
    hpt.1 (mul_nonneg hA.le (data.point h hh hh1 p (hsub' hp)).1) hN hAh
  have hx' := hsub' (ball_subset_closedBall hx)
  obtain ⟨_,_,hT,hmT,hlT,_,_,hQt⟩ := data.point t ht ht1 x hx'
  obtain ⟨_,_,hL,hmL,_,hlow,htrace,_⟩ := data.point h hh hh1 x hx'
  obtain ⟨R,hR,hdecomp⟩ := barrier_slack (T := H t x) hlow hA.le hAb
  have hsum := hT.add_posSemidef (hL.posSemidef.smul (show 0 ≤ A/2 by positivity))
  have hcmp := hc p r hr hsub x hx t h A _ c ht ht1 hh hh1 hA he hf
    (hdecomp.symm ▸ hsum.add_posSemidef hR)
  rw [hdecomp] at hcmp
  have hA1 := (hAθ.trans hθ1.le)
  have hbudget := determinant_budget hθ hK hA hA1 hAe (data.density x hx') hlT
    ((hmono hsum hR).trans hcmp)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have htr' := (htr _ _ hT hL hmT hmL A hA hA1 hbudget).trans
    (mul_le_mul_of_nonneg_left htrace hC0)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcalc : error u G t x ≤ C*K*t^2*h^(-δ) := by
    apply hQt.trans
    apply (mul_le_mul_of_nonneg_left htr' (by positivity : 0 ≤ t^2 / (n:ℝ))).trans
    exact le_of_eq (by field_simp)
  have hMN : N ≤ M := min_le_left _ _
  linarith [mul_le_mul_of_nonneg_left hMN hθ.le]

end InteriorCMA
