import PDEWeak.RoughHarnackDef
import KEBall.DirichletPointwiseHarnack

/-!
# Exponent-one weak Harnack on arbitrary real balls

We adapt the coefficient normalization of KEBall to ordinary volume
on a variable ball. The function has just one continuous derivative.
The test inequality uses the original measurable coefficient.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Filter Metric MeasureTheory Set InnerProductSpace KEBall
open scoped ContDiff ENNReal Gradient Topology RealInnerProductSpace
noncomputable section
namespace PDEWeak.RoughHarnack
variable {n : ℕ} {c K S R : ℝ}
local notation "X" => E n

variable {Ω : Set (E n)} {A : E n → E n →L[ℝ] E n} {u : E n → ℝ} {p : E n}

theorem Elliptic.mono (h : Elliptic Ω A c K) {s : Set X} (hs : s ⊆ Ω) :
    Elliptic s A c K :=
  ⟨h.measurable.mono_measure (Measure.restrict_mono hs le_rfl),
    ae_restrict_of_ae_restrict_of_subset hs h.bounded,
    ae_restrict_of_ae_restrict_of_subset hs h.coercive⟩

def Super (Ω : Set X) (A : X → X →L[ℝ] X) (u : X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in Ω, ⟪A x (∇ u x), ∇ φ x⟫

private theorem coefficient [NeZero n] (hc : 0 < c) (hK : 0 ≤ K) (h : Elliptic Ω A c K) :
    ∃ B : DeGiorgi.NormalizedEllipticCoeff (2*n) Ω, B.1.Λ = (K/c)^2 + 1 ∧
      ∀ᵐ x ∂volume.restrict Ω, ∀ v : X,
        DeGiorgi.matMulE (B.1.a x) v = c⁻¹ • A x v := by
  let F := h.measurable.mk A
  let M (x : X) := dirichletRealCoefficientMatrix (c⁻¹ • F x)
  have eq (x v : X) : DeGiorgi.matMulE (M x) v = c⁻¹ • F x v := by
    unfold M
    rw [dirichletRealCoefficientMatrix_action,smul_apply]
  have hm (i j : Fin (2*n)) : Measurable (fun x => M x i j) := by
    have hf := (ContinuousLinearMap.measurable_apply (EuclideanSpace.single j 1)).comp
      h.measurable.measurable_mk
    have he := hf.const_inner (𝕜 := ℝ) (c := EuclideanSpace.single i (1 : ℝ))
    simpa only [M,F,dirichletRealCoefficientMatrix,smul_apply,PiLp.smul_apply,smul_eq_mul,
      EuclideanSpace.inner_single_left,map_one,one_mul,Function.comp_def] using he.const_mul c⁻¹
  have heq : A =ᵐ[volume.restrict Ω] F := h.measurable.ae_eq_mk
  have hlo : ∀ᵐ x ∂volume.restrict Ω, ∀ v : X,
      ‖v‖^2 ≤ ⟪v,DeGiorgi.matMulE (M x) v⟫ := by
    filter_upwards [heq,h.coercive] with x hx hc'
    intro v
    rw [eq,← hx,real_inner_smul_right,real_inner_comm]
    exact (le_inv_mul_iff₀ hc).mpr (hc' v)
  have hhi : ∀ᵐ x ∂volume.restrict Ω, ∀ v : X,
      ‖DeGiorgi.matMulE (M x) v‖ ≤ K/c * ‖v‖ := by
    filter_upwards [heq,h.bounded] with x hx hk
    intro v
    rw [eq,← hx,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,div_eq_inv_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (((A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg v))) (by positivity)
  let B : DeGiorgi.EllipticCoeff (2*n) Ω := {
    a := M
    lam := 1
    Λ := (K/c)^2 + 1
    measurable_comp := hm
    hlam := by norm_num
    hΛ := by nlinarith only [sq_nonneg (K/c)]
    coercive := by simpa only [one_mul] using hlo
    coercive_inv := by
      filter_upwards [hlo,hhi] with x hl hu
      exact dirichletMatrix_inverse_coercive (M x) (by positivity : 0 ≤ K/c) hl hu }
  refine ⟨⟨B,rfl⟩,rfl,?_⟩
  filter_upwards [heq] with x hx v
  exact (eq x v).trans (by rw [hx])

private theorem lp_ball (p : X) (R : ℝ) {f : X → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (ball p R)) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hf.continuousOn
  let _ : IsFiniteMeasure (volume.restrict (ball p R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply MemLp.of_bound hf.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hM x (ball_subset_closedBall hx)

private theorem super_test [NeZero n] {B : DeGiorgi.NormalizedEllipticCoeff (2*n) (ball p R)}
    (hc : 0 < c)
    (hB : ∀ᵐ x ∂volume.restrict (ball p R), ∀ v : X,
      DeGiorgi.matMulE (B.1.a x) v = c⁻¹ • A x v)
    (hu : ContDiff ℝ 1 u) (h : Super (ball p R) A u) : DeGiorgi.IsSupersolution B.1 u := by
  let w : DeGiorgi.MemW1pWitness 2 u (ball p R) := {
    memLp := lp_ball p R hu.continuous
    weakGrad := ∇ u
    weakGrad_component_memLp := by
      intro i
      have hf : Continuous (fun x => (∇ u x) i) := by
        rw [← deGiorgi_smoothGradField_eq_gradient]
        exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact lp_ball p R hf
    isWeakGrad := by
      rw [← deGiorgi_smoothGradField_eq_gradient]
      intro i
      exact DeGiorgi.HasWeakPartialDeriv.of_contDiff isOpen_ball hu }
  apply DeGiorgi.IsSupersolution.of_nonnegative_smooth_tests isOpen_ball B.1 w.memW1p
  intro q ψ hψ hnonneg
  have hgrad : q.weakGrad =ᵐ[volume.restrict (ball p R)] ∇ u :=
    DeGiorgi.MemW1pWitness.ae_eq isOpen_ball q w
  refine (mul_nonneg (inv_nonneg.mpr hc.le) (h ψ hψ.1 hψ.2.1 hψ.2.2 hnonneg)).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hgrad,hB] with x hx hBx
  change _ = ⟪DeGiorgi.matMulE (B.1.a x) (q.weakGrad x), DeGiorgi.smoothGradField ψ x⟫
  rw [hx,hBx,deGiorgi_smoothGradField_eq_gradient,real_inner_smul_left]

theorem ball_volume (p : X) (hR : 0 < R) :
    volume.real (ball p R) = R^(2*n) * volume.real (ball (0:X) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ p hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [KEBall.E,measureReal_def]

theorem quarter (hn : 2 ≤ n) (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : X → X →L[ℝ] X) (u : X → ℝ) (p : X) (R : ℝ),
      0 < R → Elliptic (ball p R) A c K → ContDiff ℝ 1 u →
      Super (ball p R) A u → (∀ x ∈ ball p R, 0 < u x) →
      ∀ y ∈ ball p (R/4), (∫ x in ball p (R/4), u x) ≤ R^(2*n) * (C * u y) := by
  let _ : NeZero n := ⟨by omega⟩
  have hd : 2 < ((2*n:ℕ):ℝ) := by exact_mod_cast (show 2 < 2*n by omega)
  let d := ((2*n:ℕ):ℝ)
  have hd0 : 0 < d := (by norm_num : (0:ℝ) < 2).trans hd
  let q := (d-2)/d
  have hq : 0 < q := div_pos (sub_pos.mpr hd) hd0
  have hq1 : q < 1 := (div_lt_one hd0).mpr (by linarith)
  have he : q*d = d-2 := div_mul_cancel₀ _ hd0.ne'
  let C := (DeGiorgi.CWeakHarnack (2*n) hd / (1-q)^DeGiorgi.weakHarnackDecayExp (2*n)) ^
    (((K/c)^2+1)^((1:ℝ)/2))
  have hC : 0 ≤ C := Real.rpow_nonneg (div_nonneg
    (zero_le_one.trans (DeGiorgi.one_le_C_weakHarnack hd))
    (Real.rpow_nonneg (sub_nonneg.mpr hq1.le) _)) _
  refine ⟨C,hC,?_⟩
  intro A u p R hR hA hu hs hp y hy
  obtain ⟨B,hl,hB⟩ := coefficient hc hK hA
  have ha := super_test (B := B) hc hB hu hs
  have h := DeGiorgi.weak_harnack_on_ball hd hR B hq hq1 hp ha
  have hinf := dirichlet_essInf_affine_le_of_positive_continuous hR hu.continuous.continuousOn hp hy
  have hd' : Module.finrank ℝ (DeGiorgi.AmbientSpace (2*n)) = 2*n := by
    simp [DeGiorgi.AmbientSpace]
  have hj : (R^(2*n))⁻¹ * (∫ x in ball p (R/4), |u x|) ≤ C * u y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hinf hC)
    simpa only [hd', show ((2*n:ℕ):ℝ) = d from rfl, he, div_self (show d-2 ≠ 0 from (sub_pos.mpr hd).ne'),
      Real.rpow_one,hl,C] using h
  apply le_trans _ ((inv_mul_le_iff₀ (by positivity : 0 < R^(2*n))).mp hj)
  exact (le_abs_self _).trans (abs_integral_le_integral_abs)

end PDEWeak.RoughHarnack
