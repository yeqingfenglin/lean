import PDEWeak.GreenDeterminant
import PDEWeak.LLZScaleBT

/-!
# The two Hölder density estimates of Section 3

All inputs are on the original open ball. Translation to the origin
allows us to choose the constants uniformly in the centre. Continuous
extensions are used only to verify the Green identities. Both conclusions
involve the Green error of the original potential.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Metric Set MeasureTheory InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β m L θ : ℝ}
local notation "X" => ComplexModel n

/-- Prepare the two-scale argument at the origin from the weak equation.
The positive constants are fixed before the potential and the density. -/
private theorem holder_scales (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (K : ℝ) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) :
    ∃ B κ d : ℝ, Parameters n (1-α) B κ d ∧
    ∀ (o : X) (u f : X → ℝ), BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      ∃ v g : X → ℝ,
        ScaleEstimates n 0 v g (green v) (averageHessian v) (1-α) β B κ d ∧
        LowerComparison 0 v g (green v) (averageHessian v) ∧
        ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall (0:X) 1,
          error v (green v) t z = error u (green u) t (o+z) := by
  let _ : NeZero n := ⟨by omega⟩
  let b := m ^ (n:ℝ)⁻¹
  let G := M ^ (n:ℝ)⁻¹
  let D := L / b^(n-1)
  let B := max (max 1 K) (max (G^n) (D*n*G^(n-1)))
  have hb : 0 < b := Real.rpow_pos_of_pos hm _
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 < B := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hK : K ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hG : G^n ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hD' : D*n*G^(n-1) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have P := Parameters.of_alpha hn hα hα1 hB
    (show 0 < b^n / ((n:ℝ)*B)^(n-1) by positivity) (pow_pos hb n)
  refine ⟨_,_,_,P,?_⟩
  intro o u f hs grad hv hh
  have ha := alpha_positive hn hα
  have hi : MapsTo (fun z => o + (1:ℝ) • z) (ball (0:X) 2) (ball o 2) := by
    intro z hz
    simpa only [one_mul] using zoom_mem o (R := 2) one_pos hz
  have hz : BTSolution (interiorBall 0) (zoom o 1 u) (pull o 1 f) := hs.zoom one_pos hi
  have hg : GradientBound (zoom o 1 u) (ball 0 2) α B := by
    have h := GradientBound.zoom (R := 2) (p := o) (a := 1) (u := u)
      (α := α) (K := B) one_pos (by simpa using grad.enlarge hK)
    simpa using h
  have hd (x : X) (hx : x ∈ ball 0 2) (y : X) (hy : y ∈ ball 0 2) :
      |pull o 1 f x - pull o 1 f y| ≤ L * dist y x ^ β := by
    simpa only [pull,one_smul,dist_add_left] using hh _ (hi hx) _ (hi hy)
  obtain ⟨v,w,hv',hw,he,hef,ht⟩ := interior_extensions hz ha hβ hB hg hd
  have hgrad := gradient_congr isOpen_ball he hg
  have hwv (x : X) (hx : x ∈ ball 0 2) : m ≤ w x ∧ w x ≤ M := by
    rw [← hef hx]
    exact hv _ (hi hx)
  have hw0 (x : X) (hx : x ∈ ball 0 2) := hm.le.trans (hwv x hx).1
  have hroot : Continuous (root w) := hw.rpow_const (fun _ => Or.inr (by positivity))
  have hpow (x : X) (hx : x ∈ ball 0 2) : root w x ^ n = w x :=
    Real.rpow_inv_natCast_pow (hw0 x hx) (NeZero.ne n)
  have hr : RootBound 0 (root w) b G β D := by
    apply RootBound.of_holder (by omega) hb hL hβ hroot
    · intro x hx
      exact ⟨Real.rpow_le_rpow hm.le (hwv x hx).1 (by positivity),
        Real.rpow_le_rpow (hw0 x hx) (hwv x hx).2 (by positivity)⟩
    intro x hx y hy
    rw [hpow x hx,hpow y hy,← hef hx,← hef hy]
    exact (le_abs_self _).trans (hd x hx y hy)
  have ht' : BTSolution (interiorBall 0) v (fun z => root w z ^ n) := by
    apply ht.congr_ae
    filter_upwards [ae_restrict_mem (interiorBall (0:X)).isOpen.measurableSet] with x hx
    exact (hpow x hx).symm
  have hmix := ht.mixed_continuous (by omega) hv' (hgrad.one ha) hw
  have hc (x : X) (_ : x ∈ ball 0 1) :
      UpperSemicontinuousAt (fun z => root w z ^ n) x :=
    (hroot.pow n).continuousAt.upperSemicontinuousAt
  have hin : ChartInput 0 v (root w) :=
    ⟨ht'.strictComparison (by omega) hv'.continuousOn
      (show ball (0:X) 1 ⊆ ball 0 2 from ball_subset_ball (by norm_num)) hc,
      fun t hp ht1 z h => hmix t hp z (interior_inclusion h ht1)⟩
  have laws := (hin.toAnalyticInput hgrad ha).toLaws hv'
    (psh_submean_every_ball ht.equation.1.1) hgrad ha hc
    (fun t hp ht1 z h => hb.le.trans (hr.lower t hp ht1 z h).1)
  refine ⟨v,_,laws.scales (by omega) ha.le hB hb hD hG hD' hgrad hr,
    laws.to_comparison,?_⟩
  intro t hp ht1 z h
  have hsub := interior_inclusion h ht1
  have heq : error v (green v) t z = error (zoom o 1 u) (green (zoom o 1 u)) t z := by
    unfold error
    rw [(green_germ he hp hsub).eq_of_nhds,he (hsub (mem_closedBall_self hp.le))]
  rw [heq,error_zoom u o z one_pos]
  simp

/-- Proposition 3.1. The small open ball can touch the boundary of the
unit ball. The contact argument uses its closed half ball and the upper
bound on the entire open ball, at a cost of a fixed factor of 2^γ. -/
theorem proposition_3_1 (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (K : ℝ) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L)
    (hθ : 0 < θ) (hθ' : θ < 1) :
    let δ := 1-α
    let τ := 1-β/2
    let γ := β*δ/(τ*(2-(n:ℝ)*δ))
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ), BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      ∀ p r, 0 < r → r ≤ 1 → ball p r ⊆ ball o 1 → ∀ t, 0 < t → t ≤ 1/2 →
        error u (green u) t p ≤ θ * sSup (error u (green u) t '' ball p r) +
          C * r^(-γ) * t^(2-τ*δ) := by
  intro δ τ γ
  obtain ⟨B,κ,d,P,h⟩ := holder_scales hn hα hα1.le hβ K hm M hL
  obtain ⟨C,hC,hlocal⟩ := holder_local (0:X) P (sub_pos.mpr hα1) hβ hβ1 hθ hθ'
  refine ⟨C*2^γ,by positivity,?_⟩
  intro o u f hs grad hv hh p r hr hr' hi t ht ht'
  obtain ⟨v,g,hdata,hcomp,he⟩ := h o u f hs grad hv hh
  have hsub (x : X) (hx : x ∈ ball p r) : x-o ∈ closedBall (0:X) 1 := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact (mem_ball.mp (hi hx)).le
  have hb : BddAbove (error u (green u) t '' ball p r) := by
    refine ⟨B*t^(2-δ),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hl := (hdata.point t ht ht' _ (hsub x hx)).2.1
    rw [he t ht ht' _ (hsub x hx),add_sub_cancel] at hl
    exact hl
  have htiny (x : X) (hx : x ∈ closedBall (p-o) (r/2)) : o+x ∈ ball p r := by
    have hx' : x ∈ ball (p-o) r := closedBall_subset_ball (half_lt_self hr) hx
    have hd : dist (o+x) (o+(p-o)) = dist x (p-o) := dist_add_left _ _ _
    rw [add_sub_cancel] at hd
    rwa [mem_ball,hd]
  have hsmall : closedBall (p-o) (r/2) ⊆ ball (0:X) 1 := by
    intro x hx
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hi (htiny x hx)
  have hbound (x : X) (hx : x ∈ closedBall (p-o) (r/2)) :
      error v (green v) t x ≤ sSup (error u (green u) t '' ball p r) := by
    rw [he t ht ht' x (ball_subset_closedBall (hsmall hx))]
    exact le_csSup hb (mem_image_of_mem _ (htiny x hx))
  have hmain := hlocal v g _ _ hdata hcomp t ht ht' _ _ (half_pos hr)
    (by linarith) hsmall _ hbound
  rw [he t ht ht' _ (hsub p (mem_ball_self hr)),add_sub_cancel] at hmain
  have heq : (r/2)^(-γ) = r^(-γ)*2^γ := by
    rw [Real.div_rpow hr.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
  apply hmain.trans_eq
  change _ + (r/2)^(-γ) * (C*t^(2-τ*δ)) = _
  rw [heq]
  ring

/-- Proposition 3.2 with μ = 1 − α. The weighted maximum argument also
controls the closed half ball. For μ = 0 the initial Taylor bound suffices. -/
theorem proposition_3_2 (hn : 2 ≤ n) (hα : 1-2/(n:ℝ) < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β < 1) (K : ℝ) (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : X) (u f : X → ℝ), BTSolution (interiorBall o) u f →
      GradientBound u (ball o 2) α K →
      (∀ z ∈ ball o 2, m ≤ f z ∧ f z ≤ M) →
      (∀ x ∈ ball o 2, ∀ y ∈ ball o 2, |f x - f y| ≤ L * dist y x ^ β) →
      GreenBound o u (2-(1-β/2)*(1-α)) C := by
  obtain ⟨B,κ,d,P,h⟩ := holder_scales hn hα hα1 hβ K hm M hL
  obtain ⟨C,hC,hhalf⟩ := holder_interior (0:X) P hβ hβ1
  refine ⟨C,hC,?_⟩
  intro o u f hs grad hv hh t ht ht' z hz
  obtain ⟨v,g,hdata,hcomp,he⟩ := h o u f hs grad hv hh
  have hz' : z-o ∈ closedBall (0:X) (1/2) := by
    rwa [mem_closedBall,dist_zero_right,← dist_eq_norm]
  have hest := hhalf v g _ _ hdata hcomp t ht ht' _ hz'
  rw [he t ht ht' _ (closedBall_subset_closedBall (by norm_num) hz'),add_sub_cancel] at hest
  exact hest

end PDEWeak
