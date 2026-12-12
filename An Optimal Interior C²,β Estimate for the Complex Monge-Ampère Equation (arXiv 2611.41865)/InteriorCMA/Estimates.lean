import InteriorCMA.TwoScale
import InteriorCMA.Radius
import InteriorCMA.Matrix

/-!
# Interior Green error estimates

The constants are quantified before the functions, radii, and centres.
This combines the contact and matrix arguments with the radius selection
and absorption. The remaining PDE inputs are `ScaleEstimates` (Section 2)
and `LowerComparison` (the lower-test part of comparison).
-/
set_option autoImplicit false
open Metric Set
open scoped ComplexOrder MatrixOrder

namespace InteriorCMA

/-- Numerical hypotheses, written with the strict exponent gap from the paper. -/
structure Parameters (n : ℕ) (δ K κ m : ℝ) : Prop where
  dim : 2 ≤ n
  nonneg : 0 ≤ δ
  gap : 0 < 2 - (n:ℝ) * δ
  Kpos : 0 < K
  κpos : 0 < κ
  mpos : 0 < m

variable {n : ℕ} {δ K κ m β : ℝ}

theorem Parameters.of_alpha {α : ℝ} (hn : 2 ≤ n)
    (hα : 1 - 2 / (n:ℝ) < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hκ : 0 < κ) (hm : 0 < m) :
    Parameters n (1-α) K κ m := by
  refine ⟨hn, sub_nonneg.mpr hα1, ?_, hK, hκ, hm⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := (lt_div_iff₀ hn').mp (show 1-α < 2 / (n:ℝ) by linarith)
  linarith

theorem Parameters.delta_le (P : Parameters n δ K κ m) : δ ≤ 2 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast P.dim
  nlinarith [P.gap, P.nonneg]

theorem Parameters.gap_le (P : Parameters n δ K κ m) : 2 - (n:ℝ)*δ ≤ 2 :=
  sub_le_self _ (mul_nonneg (by positivity) P.nonneg)

variable {E : Type*} [MetricSpace E] [ProperSpace E] (o : E)

/-- Uniform bound for all admissible second scales. -/
theorem contact_estimate (P : Parameters n δ K κ m) (β : ℝ)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u f : E → ℝ) G H,
    ScaleEstimates n o u f G H δ β K κ m → LowerComparison o u f G H →
    ∀ p r t M, 0 < r → closedBall p r ⊆ ball o 1 → 0 < t → t ≤ 1/2 →
    (∀ z ∈ closedBall p r, error u G t z ≤ M) →
    ∀ h : ℝ, 0 < h → h ≤ 1/2 →
    h^(2-(n:ℝ)*δ) ≤ min (1/4) (θ*κ/(4*K))*r^2 → t^β*h^2 ≤ t^2 →
    error u G t p ≤ θ*M + B*t^2*h^(-δ) := by
  have hK := P.Kpos
  let D := K*((n:ℝ)*2^(n-1)+θ⁻¹)
  obtain ⟨C,hC,htr⟩ := trace_comparison P.dim P.mpos (show 0 ≤ D by dsimp [D]; positivity)
  refine ⟨(C+1)*K, by positivity, ?_⟩
  intro u f G H data hc p r t M hr hsub ht ht1 hM h hh hh1 hfit hβ
  apply two_scale P.dim P.nonneg P.delta_le hK hθ hθ1
    (show 1 ≤ C+1 by linarith) data hc det_re_add_ge _ hr hsub ht ht1 hh hh1
    (hfit.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg r))) hβ hM
  intro T L hT hL hmT hmL A hA hA1 hinc
  have htrace : 0 ≤ L.trace.re := (RCLike.nonneg_iff.mp hL.posSemidef.trace_nonneg).1
  exact (htr T L hT hL hmT hmL A hA hA1 hinc).trans
    (mul_le_mul_of_nonneg_right (by linarith) htrace)

/-- Local comparison (3.1) or (4.11), in upper-bound form. -/
def LocalEstimate (n : ℕ) (δ β K κ m γ θ C a : ℝ) : Prop :=
  ∀ (u f : E → ℝ) G H, ScaleEstimates n o u f G H δ β K κ m →
  LowerComparison o u f G H →
  ∀ t, 0 < t → t ≤ 1/2 → ∀ p r, 0 < r → r ≤ 1 → closedBall p r ⊆ ball o 1 →
  ∀ M, (∀ z ∈ closedBall p r, error u G t z ≤ M) →
    error u G t p ≤ θ*M + r^(-γ)*(C*t^a)

/-- The Hölder choice gives the radius exponent of Proposition 3.1. -/
theorem holder_local (P : Parameters n δ K κ m) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ1 : β < 1) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    let τ := 1-β/2
    let γ := β*δ/(τ*(2-(n:ℝ)*δ))
    ∃ C : ℝ, 0 < C ∧ LocalEstimate o n δ β K κ m γ θ C (2-τ*δ) := by
  intro τ γ
  let c := min (1/4) (θ*κ/(4*K))
  have hK := P.Kpos
  have hκ := P.κpos
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB,hscale⟩ := contact_estimate o P β hθ hθ1
  refine ⟨B+K*c^(-γ/2), by positivity, ?_⟩
  intro u f G H data hcomp t ht ht1 p r hr hr1 hsub M hM
  have hp := mem_closedBall_self (x := p) hr.le
  have hpt := data.point t ht ht1 p (ball_subset_closedBall (hsub hp))
  exact holder_radii ht hr hr1 hc (min_le_left _ _) hβ hβ1 hδ P.gap P.gap_le
    hK hB.le (mul_nonneg hθ.le (hpt.1.trans (hM p hp))) hpt.2.1
    (hscale u f G H data hcomp p r t M hr hsub ht ht1 hM)

/-- The fixed-scale branch with a local radius. For n≥2 the radius exponent
is no larger than the one in Proposition 4.2. -/
theorem quadratic_local (P : Parameters n δ K κ m)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) :
    let γ := 2*δ/(2-(n:ℝ)*δ)
    ∃ C : ℝ, 0 < C ∧ LocalEstimate o n δ 2 K κ m γ θ C 2 := by
  intro γ
  let c := min (1/4) (θ*κ/(4*K))
  have hK := P.Kpos
  have hκ := P.κpos
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB,hscale⟩ := contact_estimate o P 2 hθ hθ1
  refine ⟨B*c^(-γ/2), by positivity, ?_⟩
  intro u f G H data hcomp t ht ht1 p r hr hr1 hsub M hM
  rw [Real.rpow_two]
  exact quadratic_radii hr hr1 hc (min_le_left _ _) P.gap P.gap_le
    (hscale u f G H data hcomp p r t M hr hsub ht ht1 hM)

/-- Quantitative interior estimate on the closed half ball. -/
def InteriorEstimate (n : ℕ) (δ β K κ m C a : ℝ) : Prop :=
  ∀ (u f : E → ℝ) G H, ScaleEstimates n o u f G H δ β K κ m →
  LowerComparison o u f G H →
  ∀ t, 0 < t → t ≤ 1/2 → ∀ z ∈ closedBall o (1/2),
    0 ≤ error u G t z ∧ error u G t z ≤ C*t^a

theorem interior_of_local {γ a : ℝ} (hγ : 0 < γ)
    (hlocal : ∀ θ, 0 < θ → θ < 1 →
      ∃ C : ℝ, 0 < C ∧ LocalEstimate o n δ β K κ m γ θ C a) :
    ∃ C : ℝ, 0 < C ∧ InteriorEstimate o n δ β K κ m C a := by
  obtain ⟨hθ,hθ1⟩ := absorbFactor_mem hγ.le
  obtain ⟨C,hC,hL⟩ := hlocal _ hθ hθ1
  refine ⟨2 * (2:ℝ)^γ * 2^γ * C, by positivity, ?_⟩
  intro u f G H data hcomp t ht ht1 z hz
  have hnn (x) (hx : x ∈ closedBall o 1) := (data.point t ht ht1 x hx).1
  refine ⟨hnn z (closedBall_subset_closedBall (by norm_num) hz), ?_⟩
  rw [mul_assoc _ C]
  exact weighted_absorption hγ (by positivity) (data.cont _ ht ht1) hnn
    (hL u f G H data hcomp t ht ht1) z hz

/-- Proposition 3.2 from Section 2 estimates and lower-test comparison.
The endpoint δ=0 also follows from the original scale bound. -/
theorem holder_interior (P : Parameters n δ K κ m)
    (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ InteriorEstimate o n δ β K κ m C (2-(1-β/2)*δ) := by
  rcases P.nonneg.eq_or_lt with hd | hd
  · subst δ
    refine ⟨K, P.Kpos, ?_⟩
    intro u f G H data _ t ht ht1 z hz
    have hp := data.point t ht ht1 z (closedBall_subset_closedBall (by norm_num) hz)
    rw [mul_zero]
    exact ⟨hp.1,hp.2.1⟩
  have hg := P.gap
  have hτ : 0 < 1-β/2 := by linarith
  exact interior_of_local o (show 0 < β*δ/((1-β/2)*(2-(n:ℝ)*δ)) by positivity)
    (fun _ => holder_local o P hd hβ hβ1)

/-- The local quadratic error in (4.13) on the half ball, before the
translation/dilation step to cover all of B₁. -/
theorem quadratic_interior (P : Parameters n δ K κ m) :
    ∃ C : ℝ, 0 < C ∧ InteriorEstimate o n δ 2 K κ m C 2 := by
  rcases P.nonneg.eq_or_lt with hd | hd
  · subst δ
    refine ⟨K, P.Kpos, ?_⟩
    intro u f G H data _ t ht ht1 z hz
    have hp := data.point t ht ht1 z (closedBall_subset_closedBall (by norm_num) hz)
    exact ⟨hp.1, by simpa using hp.2.1⟩
  have hg := P.gap
  exact interior_of_local o (show 0 < 2*δ/(2-(n:ℝ)*δ) by positivity)
    (fun _ => quadratic_local o P)

end InteriorCMA
