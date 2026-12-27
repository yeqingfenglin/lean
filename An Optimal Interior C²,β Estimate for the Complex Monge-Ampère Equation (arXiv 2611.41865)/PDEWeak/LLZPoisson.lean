import PDEWeak.LLZPoissonReplacement
import PDEWeak.LLZCampanatoDyadic

/-!
# Pointwise Poisson estimate by dyadic harmonic replacement

At each scale replace the solution by an entire harmonic function.
The error between successive replacements on the smaller ball is of
order 2+β. Their cubic Taylor errors form a geometric sum controlled by
the smallest scale because β < 1. This gives quadratic approximation
without any hypothesis on the oscillation of the source away from the
centre.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Laplacian
open scoped ContDiff
noncomputable section
namespace PDEWeak
open Campanato
namespace LLZPoisson

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E → ℝ} {o : E} {r R s β M C D : ℝ}

private def Cubic (v : E → ℝ) (o : E) (r C : ℝ) : Prop :=
  ∃ (c : ℝ) (L : E →L[ℝ] ℝ) (H : Hess E), (∀ a b, H a b = H b a) ∧
    ∀ y ∈ closedBall o r, |v y - poly c L H (y-o)| ≤ C * dist y o ^ 3

private theorem Cubic.mono (h : Cubic v o r C) (hD : C ≤ D) : Cubic v o r D := by
  obtain ⟨c,L,H,hs,hb⟩ := h
  exact ⟨c,L,H,hs,fun y hy => (hb y hy).trans
    (mul_le_mul_of_nonneg_right hD (by positivity))⟩

private theorem Cubic.step (hu : Cubic u o r C) (hd : Cubic (v-u) o s D)
    (hs : s ≤ r) : Cubic v o s (C+D) := by
  obtain ⟨a,L,H,hH,hb⟩ := hu
  obtain ⟨b,K,P,hP,hc⟩ := hd
  refine ⟨a+b, L+K, H+P, fun x y => ?_, ?_⟩
  · simp only [add_apply, hH x y, hP x y]
  intro y hy
  have h := (abs_add_le _ _).trans
    (add_le_add (hb y (closedBall_subset_closedBall hs hy)) (hc y hy))
  have he : v y - poly (a+b) (L+K) (H+P) (y-o) =
      u y - poly a L H (y-o) + ((v-u) y - poly b K P (y-o)) := by
    simp only [poly, Pi.sub_apply, add_apply]
    ring
  rw [he, add_mul]
  exact h

private def weight (s β : ℝ) := s^(2+β) / s^3

private theorem weight_half (hs : 0 < s) (β : ℝ) :
    weight (s/2) β = (8 / (2:ℝ)^(2+β)) * weight s β := by
  unfold weight
  rw [Real.div_rpow hs.le (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

private theorem choose_factor (hC : 0 < C) (hβ : β < 1) :
    ∃ D : ℝ, 0 < D ∧ 3*C ≤ D ∧ D + 32*C ≤ D * (8 / (2:ℝ)^(2+β)) := by
  let q := 8 / (2:ℝ)^(2+β)
  have hq : 1 < q := by
    apply (one_lt_div (by positivity : 0 < (2:ℝ)^(2+β))).mpr
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (by linarith : (2:ℝ)+β < 3)
    norm_num at h
    exact h
  have hp : 0 < q - 1 := sub_pos.mpr hq
  let D := 3*C + 32*C/(q-1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, le_add_of_nonneg_right (by positivity), ?_⟩
  have hD' : 32*C/(q-1) ≤ D := le_add_of_nonneg_left (by positivity)
  have hh := (div_le_iff₀ hp).mp hD'
  change D + 32*C ≤ D*q
  linarith only [hh]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

private theorem harmonic_cubic_constant (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ ∞ v → (∀ x, Δ v x = 0) →
      ∀ (o : E) (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ x ∈ closedBall o r, |v x| ≤ M) → Cubic v o (r/2) (C*M/r^3) := by
  obtain ⟨C,hC,h⟩ := harmonic_cubic_bound E
  refine ⟨C,hC,?_⟩
  intro v hv hΔ o r M hr hM hb
  exact ⟨v o, fderiv ℝ v o, fderiv ℝ (fderiv ℝ v) o,
    (contDiff_infty.mp hv 2).contDiffAt.isSymmSndFDerivAt (by simp),
    h v hv hΔ o r M hr hM hb⟩

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem dyadic (hβ : 0 < β) (hR : 0 < R) (hM : 0 < M)
    (hharm : ∀ v : E → ℝ, ContDiff ℝ ∞ v → (∀ x, Δ v x = 0) →
      ∀ (o : E) (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ x ∈ closedBall o r, |v x| ≤ M) → Cubic v o (r/2) (C*M/r^3))
    (hbase : 3*C ≤ D) (hstep : D + 32*C ≤ D * (8 / (2:ℝ)^(2+β)))
    (h0 : ∀ y ∈ closedBall o R, |u y| ≤ M * R^(2+β))
    (hrep : ∀ t : ℝ, 0 < t → t ≤ R →
      ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ y, Δ v y = 0) ∧
        ∀ y ∈ closedBall o t, |u y - v y| ≤ 2*M*t^(2+β)) (j : ℕ) :
    ∃ v : E → ℝ, ContDiff ℝ ∞ v ∧ (∀ y, Δ v y = 0) ∧
      (∀ y ∈ closedBall o (scale R j), |u y - v y| ≤ 2*M*scale R j^(2+β)) ∧
      Cubic v o (scale R j/2) (D*M*weight (scale R j) β) := by
  induction j with
  | zero =>
    rw [show scale R 0 = R by simp [scale]]
    obtain ⟨v,hv,hV,hb⟩ := hrep _ hR le_rfl
    have hv0 (y : E) (hy : y ∈ closedBall o R) : |v y| ≤ 3*M*R^(2+β) := by
      obtain ⟨ha,hb'⟩ := abs_le.mp (hb y hy)
      obtain ⟨hc,hd'⟩ := abs_le.mp (h0 y hy)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine ⟨v,hv,hV,hb,(hharm v hv hV o R _ hR (by positivity) hv0).mono ?_⟩
    calc
      _ = 3*C * (M * weight R β) := by unfold weight; ring
      _ ≤ D * (M * weight R β) := mul_le_mul_of_nonneg_right hbase (by
        unfold weight; positivity)
      _ = _ := by ring
  | succ j ih =>
    let s := scale R j
    have hs : 0 < s := scale_pos hR j
    rw [scale_succ]
    obtain ⟨v,hv,hV,hb,hc⟩ := ih
    obtain ⟨w,hw,hW,hb'⟩ := hrep _ (half_pos hs)
      ((half_le_self hs.le).trans (scale_le hR j))
    have hsub : closedBall o (s/2) ⊆ closedBall o s :=
      closedBall_subset_closedBall (half_le_self hs.le)
    have hdiff (y : E) (hy : y ∈ closedBall o (s/2)) : |(w-v) y| ≤ 4*M*s^(2+β) := by
      have h1 : |u y - v y| ≤ 2*M*s^(2+β) := hb y (hsub hy)
      have h2 := (hb' y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (half_pos hs).le (half_le_self hs.le) (by positivity))
        (by positivity))
      rw [Pi.sub_apply]
      obtain ⟨ha,hb''⟩ := abs_le.mp h1
      obtain ⟨hc',hd'⟩ := abs_le.mp h2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hΔd (x : E) : Δ (w-v) x = 0 := by
      rw [(contDiff_infty.mp hw 2).contDiffAt.laplacian_sub
        (contDiff_infty.mp hv 2).contDiffAt,hW,hV,sub_zero]
    have hj := hharm (w-v) (hw.sub hv) hΔd o (s/2) _ (half_pos hs) (by positivity) hdiff
    refine ⟨w,hw,hW,hb',(hc.step hj (half_le_self (half_pos hs).le)).mono ?_⟩
    change D*M*weight s β + C*(4*M*s^(2+β))/(s/2)^3 ≤ D*M*weight (s/2) β
    rw [weight_half hs]
    calc
      _ = (D+32*C)*(M*weight s β) := by unfold weight; field_simp; ring
      _ ≤ D * (8 / (2:ℝ)^(2+β)) * (M * weight s β) :=
        mul_le_mul_of_nonneg_right hstep (by unfold weight; positivity)
      _ = _ := by ring

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private theorem finish (hβ : 0 < β) (hD : 0 < D) (hM : 0 < M) (hr : 0 < r)
    (hrs : 2*r ≤ s) (hsr : s ≤ 4*r)
    (hb : ∀ y ∈ closedBall o s, |u y - v y| ≤ 2*M*s^(2+β))
    (hc : Cubic v o (s/2) (D*M*weight s β)) :
    Approx u o r ((2+D)*4^(2+β)*M*r^(2+β)) := by
  have hs : 0 < s := by linarith
  obtain ⟨c,L,H,hH,hc'⟩ := hc
  refine ⟨c,L,H,hH,?_⟩
  intro y hy
  have hyr : dist y o ≤ r := mem_closedBall.mp hy
  have hys : dist y o ≤ s := by linarith
  have hb' := hb y (mem_closedBall.mpr hys)
  have hh := hc' y (mem_closedBall.mpr (by linarith))
  have hv : |v y - poly c L H (y-o)| ≤ D*M*s^(2+β) := by
    refine (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg hys 3) (by unfold weight; positivity))).trans_eq ?_
    unfold weight
    field_simp
  calc
    _ ≤ |u y - v y| + |v y - poly c L H (y-o)| := abs_sub_le _ _ _
    _ ≤ 2*M*s^(2+β) + D*M*s^(2+β) := add_le_add hb' hv
    _ = (2+D)*M*s^(2+β) := by ring
    _ ≤ (2+D)*M*(4*r)^(2+β) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.le hsr (by positivity)) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le]; ring

end LLZPoisson

open LLZPoisson

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {β : ℝ}

/-- The dyadic estimate also applies to continuous weak solutions when
a comparison principle supplies the harmonic replacements. -/
theorem approx_of_harmonic_replacement (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (R : ℝ), 0 < R → ∀ v : E → ℝ,
      ∀ M : ℝ, 0 < M → (∀ y ∈ closedBall o R, |v y| ≤ M * R^(2+β)) →
      (∀ t : ℝ, 0 < t → t ≤ R →
        ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ (∀ y, Δ w y = 0) ∧
          ∀ y ∈ closedBall o t, |v y - w y| ≤ 2*M*t^(2+β)) →
      ∀ r : ℝ, 0 < r → r ≤ R/4 → Approx v o r (C*M*r^(2+β)) := by
  obtain ⟨C,hC,hh⟩ := harmonic_cubic_constant E
  obtain ⟨D,hD,hd,hs⟩ := choose_factor hC hβ1
  refine ⟨(2+D)*4^(2+β),by positivity,?_⟩
  intro o R hR v M hm hb hrep r hr hrR
  obtain ⟨j,hj,hj'⟩ := scale_cover (show 0 < 2*r by positivity) (by linarith : 2*r ≤ R)
  obtain ⟨w,_,_,hw,hc⟩ := dyadic hβ hR hm hh hd hs hb hrep j
  exact finish hβ hD hm hr hj (by linarith) hw hc

/-- The scale-covariant form with the size bound measured in units of
the radius raised to the power 2+β. -/
theorem poisson_approx_radius (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (R : ℝ), 0 < R → ∀ v : E → ℝ,
      (∀ y ∈ ball o R, ContDiffAt ℝ 2 v y) → ContinuousOn v (closedBall o R) →
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closedBall o R, |v y| ≤ M * R^(2+β)) →
      (∀ y ∈ ball o R, |Δ v y| ≤ M * dist y o ^ β) →
      ∀ r : ℝ, 0 < r → r ≤ R/4 → Approx v o r (C*M*r^(2+β)) := by
  obtain ⟨C,hC,h⟩ := approx_of_harmonic_replacement E hβ hβ1
  refine ⟨C,hC,?_⟩
  intro o R hR v hv hu M hM hb hΔ r hr hrR
  rcases hM.eq_or_lt with he | hm
  · subst M
    refine ⟨0,0,0,by simp,?_⟩
    intro y hy
    have hyR := closedBall_subset_closedBall (by linarith : r ≤ R) hy
    simpa [poly] using hb y hyR
  exact h o R hR v M hm hb
    (fun _ ht htR => replacement_holder hu hv hβ.le hm hΔ ht htR) r hr hrR

/-- A bound on the solution and pointwise β-order decay of the Laplacian
at the centre imply quadratic approximation on all smaller scales. -/
theorem poisson_approx_scaled (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (R : ℝ), 0 < R → ∀ v : E → ℝ,
      (∀ y ∈ ball o R, ContDiffAt ℝ 2 v y) → ContinuousOn v (closedBall o R) →
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closedBall o R, |v y| ≤ M) →
      (∀ y ∈ ball o R, |Δ v y| ≤ M/R^2 * (dist y o / R) ^ β) →
      ∀ r : ℝ, 0 < r → r ≤ R/4 → Approx v o r (C*M*(r/R)^(2+β)) := by
  obtain ⟨C,hC,h⟩ := poisson_approx_radius E hβ hβ1
  refine ⟨C,hC,?_⟩
  intro o R hR v hv hu M hM hb hΔ r hr hrR
  have hb' (y : E) (hy : y ∈ closedBall o R) : |v y| ≤ M/R^(2+β) * R^(2+β) := by
    rw [div_mul_cancel₀ M (by positivity : R^(2+β) ≠ 0)]
    exact hb y hy
  have hΔ' (y : E) (hy : y ∈ ball o R) : |Δ v y| ≤ M/R^(2+β) * dist y o ^ β := by
    refine (hΔ y hy).trans_eq ?_
    rw [Real.div_rpow dist_nonneg hR.le, Real.rpow_add hR, Real.rpow_two]
    ring
  have he : C*M*(r/R)^(2+β) = C*(M/R^(2+β))*r^(2+β) := by
    rw [Real.div_rpow hr.le hR.le]
    ring
  rw [he]
  exact h o R hR v hv hu _ (by positivity) hb' hΔ' r hr hrR

/-- Unit ball version of the pointwise Poisson estimate. -/
theorem poisson_approx (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : E) (v : E → ℝ),
      (∀ y ∈ ball o 1, ContDiffAt ℝ 2 v y) → ContinuousOn v (closedBall o 1) →
      ∀ M : ℝ, 0 ≤ M → (∀ y ∈ closedBall o 1, |v y| ≤ M) →
      (∀ y ∈ ball o 1, |Δ v y| ≤ M * dist y o ^ β) →
      ∀ r : ℝ, 0 < r → r ≤ 1/4 → Approx v o r (C*M*r^(2+β)) := by
  obtain ⟨C,hC,h⟩ := poisson_approx_radius E hβ hβ1
  refine ⟨C,hC,?_⟩
  intro o v hv hu M hM hb
  exact h o 1 zero_lt_one v hv hu M hM (by simpa using hb)

end PDEWeak
