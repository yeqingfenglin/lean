import PDEWeak.RoughPoissonContraction
import PDEWeak.RoughPoissonJN

/-!
# Interior Lᵖ bounds from the local harmonic decomposition

The oscillation on a ball of radius r is bounded by a fixed constant
plus half the oscillation on a concentric larger ball. The starting
scales are controlled by local integrability. The local John–Nirenberg
inequality then gives all finite moments.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal
open PshLines.FirstPass (ComplexModel)
open InteriorCMA.Poisson InteriorCMA.Annuli
noncomputable section
namespace PDEWeak.RoughPoisson
variable {n : ℕ} {o z : ComplexModel n} {F : ComplexModel n → ℝ} {R B : ℝ}
local notation "X" => ComplexModel n
local notation "d" => Module.finrank ℝ (ComplexModel n)

/-- A local splitting F = V + harmonic, with a scale independent mean
bound for V. The harmonic part is characterized by the averaging identity. -/
def Decomposition (o : X) (R : ℝ) (F : X → ℝ) (B : ℝ) : Prop :=
  ∀ z ∈ ball o R, ∀ s : ℝ, 0 < s → 2*s ≤ R →
    ∃ V : X → ℝ, LocallyIntegrable V volume ∧
      (∫ y in ball z (2*s), |V y|) ≤ B * volume.real (ball z (2*s)) ∧
      ∀ᵐ y ∂volume.restrict (ball z s),
        approx n s (F-V) y = (F y - V y) * mass n

theorem large_oscillation (hF : LocallyIntegrable F volume) {r a : ℝ}
    (ha : 0 < a) (hz : z ∈ ball o R) (hr : a ≤ r) (hr' : r ≤ R) :
    oscillation F z r ≤ (2 * ∫ x in ball o (2*R), |F x|) / volume.real (ball (0:X) a) := by
  have hv : volume.real (ball (0:X) a) ≤ volume.real (ball z r) := by
    rw [volume_scaling _ ha,volume_scaling _ (ha.trans_le hr)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hr _) measureReal_nonneg
  have hi : ball z r ⊆ ball o (2*R) := by
    intro x hx
    exact mem_ball.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hz,dist_triangle x z o])
  rw [le_div_iff₀ (vol_pos _ ha),mul_comm]
  refine (mul_le_mul_of_nonneg_right hv (oscillation_nonneg F z r)).trans ?_
  have hh := oscillation_le hF z (ha.trans_le hr) 0
  simp only [sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (ball_int hF o (2*R)).abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hi)) (by norm_num))

theorem uniform_step [NeZero n] (hF : LocallyIntegrable F volume)
    (hsplit : Decomposition o R F B) :
    ∃ l K : ℝ, 2 ≤ l ∧ ∀ z ∈ ball o R, ∀ r : ℝ, 0 < r → l * r ≤ R →
      oscillation F z r ≤ K + oscillation F z (l * r) / 2 := by
  obtain ⟨A,ha⟩ := (rho_compact (E := X) n).exists_bound_of_continuous (rho_smooth n).continuous
  have hA := (norm_nonneg _).trans (ha 0)
  obtain ⟨D,hD,hd⟩ := derivative_bound (rho_compact (E := X) n) (rho_smooth n)
  have hm : 0 < mass n := mass_pos n
  have hv : 0 ≤ twiceVolume n := by unfold twiceVolume; positivity
  let l := 1 + 4 * D * twiceVolume n / mass n
  have hl : 1 ≤ l := le_add_of_nonneg_right (by positivity)
  have hl' : 0 < l := by linarith
  have hrate : 4 * D * twiceVolume n ≤ l * mass n := (div_le_iff₀ hm).mp
    (show 4 * D * twiceVolume n / mass n ≤ l from le_add_of_nonneg_left zero_le_one)
  refine ⟨2*l,2 * (B * (2*l)^d + A * (B * twiceVolume n) / mass n),by linarith,?_⟩
  intro z hz r hr hr'
  obtain ⟨V,hV,hb,he⟩ := hsplit z hz (l*r) (by positivity) (by linarith)
  have h := oscillation_step hF hV (by positivity : 0 < l*r) hr
    (le_mul_of_one_le_left hr.le hl) hA ha hD hd hb he
  rw [← mul_assoc, mul_div_cancel_right₀ _ hr.ne',
    show r / (l*r) = 1/l by field_simp] at h
  refine h.trans ?_
  generalize hx : oscillation F z (2*l*r) = x
  have hx0 : 0 ≤ x := hx ▸ oscillation_nonneg _ _ _
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hrate hx0]

theorem bmo [NeZero n] (hR : 0 < R) (hF : LocallyIntegrable F volume)
    (hsplit : Decomposition o R F B) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ ball o R, ∀ r : ℝ, 0 < r → r ≤ R →
      oscillation F z r ≤ M := by
  obtain ⟨l,K,hl,hstep⟩ := uniform_step hF hsplit
  have hl' : 0 < l := by linarith
  let Q := (2 * ∫ x in ball o (2*R), |F x|) / volume.real (ball (0:X) (R/l))
  let M := max 1 (max Q (2*K))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hQ : Q ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK : 2*K ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  intro z hz r hr hr'
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (R/r) (by linarith : 1 < l)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact (not_lt_of_ge hr' hj).elim
  | succ j ih =>
    by_cases h : l*r ≤ R
    · have hh := ih (l*r) (by positivity) h (by rwa [← mul_assoc,← pow_succ])
      linarith only [hstep z hz r hr h,hK,hh]
    · have hr0 : R/l ≤ r := (div_le_iff₀ hl').mpr (by linarith)
      exact (large_oscillation hF (by positivity) hz hr0 hr').trans hQ

theorem local_moments [NeZero n] (hR : 0 < R) (hF : LocallyIntegrable F volume)
    (hsplit : Decomposition o (6*R) F B) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ⊤) :
    MemLp F p (volume.restrict (ball o R)) := by
  obtain ⟨M,hM,hm⟩ := bmo (by positivity) hF hsplit
  refine moments hR hM hF ?_ p hp hp'
  intro z r hr hi
  have hz : z ∈ ball o (6*R) := hi (mem_closedBall_self hr.le)
  have hr' : r ≤ 6*R := by
    have hvol : volume.real (closedBall z r) ≤ volume.real (ball o (6*R)) :=
      measureReal_mono hi measure_ball_lt_top.ne
    rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      volume_scaling z hr,volume_scaling o (show 0 < 6*R by positivity)] at hvol
    have hh := le_of_mul_le_mul_right hvol (vol_pos (0:X) one_pos)
    have hdim : 0 < Module.finrank ℝ X := Module.finrank_pos
    exact le_of_pow_le_pow_left₀ hdim.ne' (by positivity) hh
  exact hm z hz r hr hr'

end PDEWeak.RoughPoisson
