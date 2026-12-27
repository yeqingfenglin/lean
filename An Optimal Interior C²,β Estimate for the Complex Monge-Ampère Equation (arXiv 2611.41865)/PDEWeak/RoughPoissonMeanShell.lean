import PDEWeak.RoughPoissonMeanLimit

/-!
# A fixed average for a weakly harmonic distribution

The distribution is a second derivative of a locally integrable
function minus another locally integrable function. The difference
of the averages at consecutive dyadic scales is the Laplacian of a
smooth test supported inside the larger ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Filter Metric Set MeasureTheory Laplacian InteriorCMA.Poisson
open scoped ContDiff Topology
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughPoisson.Mean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u V p q : E → ℝ} {a b : E}

def action (u V : E → ℝ) (a b : E) (p : E → ℝ) : ℝ :=
  (∫ y, u y * D a b p y) - ∫ y, V y * p y

def average (n : ℕ) (s : ℝ) (u V : E → ℝ) (a b x : E) : ℝ :=
  action u V a b (fun y => shrink (rho n) s (x-y)) / s ^ Module.finrank ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem D_combo (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (c d : ℝ) (a b x : E) :
    D a b (c • (d • p - q)) x = c * (d * D a b p x - D a b q x) := by
  have hD (f : E → ℝ) : D a b f x = iteratedFDeriv ℝ 2 f x ![a,b] := by
    rw [iteratedFDeriv_two_apply]; rfl
  have hp' := contDiff_infty.mp hp 2
  have hq' := contDiff_infty.mp hq 2
  have hd : ContDiff ℝ (2:ℕ) (d • p) := hp'.const_smul d
  have hs : ContDiff ℝ (2:ℕ) (d • p - q) := hd.sub hq'
  rw [hD,hD p,hD q,iteratedFDeriv_const_smul_apply (a := c) hs.contDiffAt,
    iteratedFDeriv_sub_apply hd.contDiffAt hq'.contDiffAt,
    iteratedFDeriv_const_smul_apply (a := d) hp'.contDiffAt]
  rfl

private theorem integral_combo (hu : LocallyIntegrable u volume)
    (hp : Continuous p) (hc : HasCompactSupport p)
    (hq : Continuous q) (ht : HasCompactSupport q) (c d : ℝ) :
    (∫ x, u x * (c * (d * p x - q x))) =
      c * (d * (∫ x, u x * p x) - ∫ x, u x * q x) := by
  have hi : Integrable (fun x => u x * p x) volume :=
    hu.integrable_smul_right_of_hasCompactSupport hp hc
  have hj : Integrable (fun x => u x * q x) volume :=
    hu.integrable_smul_right_of_hasCompactSupport hq ht
  simp_rw [show ∀ x, u x * (c * (d * p x - q x)) = c * (d * (u x * p x) - u x * q x)
    from fun _ => by ring]
  rw [integral_const_mul,integral_sub (hi.const_mul d) hj,integral_const_mul]

private theorem action_combo (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable V volume)
    (hp : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hq : ContDiff ℝ ∞ q) (ht : HasCompactSupport q) (c d : ℝ) :
    action u V a b (c • (d • p - q)) = c * (d * action u V a b p - action u V a b q) := by
  unfold action
  simp only [D_combo hp hq,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [integral_combo hu (smoothD hp a b).continuous (compactD hc a b)
    (smoothD hq a b).continuous (compactD ht a b),
    integral_combo hv hp.continuous hc hq.continuous ht]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem D_shift (hp : ContDiff ℝ ∞ p) (a b x y : E) :
    D a b (fun z => p (x-z)) y = D a b p (x-y) := by
  simpa only [neg_one_smul,neg_sq,one_pow,one_mul,sub_eq_neg_add,D] using
    affine_hessian hp (-1) x y a b

theorem average_eq (n : ℕ) (s : ℝ) (u V : E → ℝ) (a b x : E) :
    average n s u V a b x =
      conv (D a b (shrink (rho n) s)) u x / s ^ Module.finrank ℝ E - approx n s V x := by
  simp only [average,action,D_shift ((rho_bump n).shrink_smooth _),conv,approx,
    smul_eq_mul,sub_div]

theorem cont_average (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable V volume) (a b : E) :
    Continuous (average n s u V a b) := by
  simp_rw [funext (average_eq n s u V a b)]
  exact ((cont_conv hu (smoothD ((rho_bump n).shrink_smooth s) a b).continuous
    (compactD ((rho_bump n).shrink_compact hs) a b)).div_const _).sub (cont_approx n hv hs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem shift_support (hp : Bump p) {s : ℝ} (hs : 0 < s) (x : E) :
    tsupport (fun y => shrink p s (x-y)) ⊆ ball x s := by
  intro y hy
  have hm : x-y ∈ tsupport (shrink p s) := by
    by_contra h
    have hc : Continuous (fun z => x-z) := continuous_const.sub continuous_id
    have hn : y ∉ tsupport (fun z => shrink p s (x-z)) :=
      notMem_tsupport_iff_eventuallyEq.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto (hc.tendsto y))
    exact hn hy
  have hh := hp.shrink_support hs hm
  simpa [mem_ball,dist_eq_norm,norm_sub_rev] using hh

variable {n : ℕ}
local notation "X" => ComplexModel n

theorem same_average {o x a b : X} {u V : X → ℝ} {R r s : ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable V volume)
    (h : ∀ ψ : X → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball o R →
      action u V a b (Δ ψ) = 0)
    (hx : x ∈ ball o r) (hs : 0 < s) (hs' : s ≤ R-r) :
    average n (s/2) u V a b x = average n s u V a b x := by
  have hd : Module.finrank ℝ X = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
    simp [ComplexModel]
  let ψ := fun y : X => shrink (kernel n) s (x-y)
  let P := fun t : ℝ => fun y : X => shrink (rho n) t (x-y)
  have hd' : ContDiff ℝ ∞ (fun y : X => x-y) := contDiff_const.sub contDiff_id
  have hψ : ContDiff ℝ ∞ ψ := ((kernel_bump n).shrink_smooth s).comp hd'
  have hp (t : ℝ) : ContDiff ℝ ∞ (P t) := ((rho_bump n).shrink_smooth t).comp hd'
  have hc (t : ℝ) (ht : 0 < t) : HasCompactSupport (P t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x t)
      ((subset_tsupport _).trans
        ((shift_support (rho_bump n) ht x).trans ball_subset_closedBall))
  have ht : tsupport ψ ⊆ ball o R := by
    apply (shift_support (kernel_bump n) hs x).trans
    intro y hy
    exact mem_ball.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle y x o])
  have he : Δ ψ = ((s⁻¹)^2) • (((2:ℝ)^(2*n)) • P (s/2) - P s) :=
    funext fun y => shifted_laplacian hd x y s
  have ha := h ψ hψ ht
  rw [he,action_combo hu hv (hp _) (hc _ (half_pos hs)) (hp s) (hc _ hs)] at ha
  have hz := (mul_eq_zero.mp ha).resolve_left (by positivity)
  change action u V a b (P (s/2)) / (s/2)^Module.finrank ℝ X =
    action u V a b (P s) / s^Module.finrank ℝ X
  rw [← sub_eq_zero.mp hz,hd,div_pow]
  field_simp

end PDEWeak.RoughPoisson.Mean
