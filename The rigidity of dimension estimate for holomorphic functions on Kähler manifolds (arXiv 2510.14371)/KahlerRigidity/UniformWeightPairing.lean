import KahlerRigidity.UniformWeightLaplacian

/-!
# Dual estimate for a real compact datum

The support measure enters only in the Cauchy–Schwarz inequality.
There is no inverse of a possibly degenerate Levi form.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


omit [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] in
theorem integral_square_le [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hs : μ S ≠ ⊤) {f : X → ℝ} (hf : Integrable f μ)
    (h₂ : Integrable (fun x => (f x)^2) μ) (hz : ∀ x ∉ S, f x = 0) :
    (∫ x, f x ∂μ)^2 ≤ μ.real S * ∫ x, (f x)^2 ∂μ := by
  have hz' (x) (hx : x ∉ S) : f x ^ 2 = 0 := by simp [hz x hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz']
  by_cases hm : μ.real S = 0
  · rw [hm,zero_mul,setIntegral_measure_zero _ ((measureReal_eq_zero_iff hs).mp hm)]
    norm_num
  let v := μ.real S
  have hv : 0 < v := lt_of_le_of_ne measureReal_nonneg (Ne.symm hm)
  let a := ∫ x in S, f x ∂μ
  have h : 0 ≤ ∫ x in S, (v^2 * (f x)^2 - (2*v*a) * f x + a^2) ∂μ :=
    integral_nonneg fun x => by
      change (0 : ℝ) ≤ v^2 * (f x)^2 - (2*v*a) * f x + a^2
      nlinarith only [sq_nonneg (v*f x - a)]
  have h₁ := h₂.integrableOn (s := S) |>.const_mul (v^2)
  have h₃ := hf.integrableOn (s := S) |>.const_mul (2*v*a)
  have h₄ : Integrable (fun x => v^2 * (f x)^2 - (2*v*a) * f x) (μ.restrict S) := h₁.sub h₃
  rw [integral_add h₄ (integrableOn_const hs),
    integral_sub h₁ h₃,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at h
  change 0 ≤ v^2 * (∫ x in S, (f x)^2 ∂μ) - 2*v*a*a + v*a^2 at h
  change a^2 ≤ v * _
  exact le_of_mul_le_mul_left (by linarith only [h]) hv

variable [MeasurableSpace X] [BorelSpace X]

theorem integrable_mul_adjoint (D : LeviCivitaData g) {φ u : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hu : ContMDiff Iᵣ R ∞ u)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport V) :
    Integrable (fun x => u x * adjoint D φ V x * Real.exp (-φ x)) g.volumeMeasure :=
  ((hu.continuous.mul (adjoint_smooth D hφ hV).continuous).mul
    hφ.continuous.neg.rexp).integrable_of_hasCompactSupport
    (adjoint_support D φ hV hc).mul_left.mul_right

theorem integrable_paired_square (D : LeviCivitaData g) {φ ψ : X → ℝ} {V : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hψ : ContMDiff Iᵣ R ∞ ψ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hc : HasCompactSupport ψ) :
    Integrable (fun x => (mvfderiv Iᵣ ψ x (V x) * Real.exp (-φ x))^2) g.volumeMeasure := by
  have hf : ContMDiff Iᵣ R ∞ (fun y => mvfderiv Iᵣ ψ y (V y)) :=
    fun y => LeviCivitaData.contMDiffAt_mvfderiv_apply (hψ y) (hV y)
  apply ((hf.continuous.mul hφ.continuous.neg.rexp).pow 2).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun z hz => ?_
  by_contra hn
  have he : mvfderiv Iᵣ ψ z (V z) = 0 := by
    rw [← D.inner_gradient,D.gradient_eq_zero_of_notMem_tsupport hn,map_zero]
    rfl
  exact hz (by simp [he])

variable [PreconnectedSpace X]

theorem integral_inner_weightedLaplacian {φ a b c d : X → ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hc : ContMDiff Iᵣ R ∞ c) (hd : ContMDiff Iᵣ R ∞ d)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b) :
    (∫ x, ⟪(c x : ℂ) + Complex.I * d x,weightedLaplacian K φ a b x⟫_ℝ *
      Real.exp (-φ x) ∂g.volumeMeasure) =
      ∫ x, g.inner x (dbar K c d x) (dbar K a b x) * Real.exp (-φ x) ∂g.volumeMeasure := by
  let V := dbar K a b
  have hV := dbar_smooth K ha hb
  have ht := dbar_support K ca cb
  have hJ := rotate_smooth K hV
  have hj := rotate_support K ht
  have he (x : X) : ⟪(c x : ℂ) + Complex.I * d x,weightedLaplacian K φ a b x⟫_ℝ *
      Real.exp (-φ x) = c x * adjoint D φ V x * Real.exp (-φ x) -
        d x * adjoint D φ (K.rotate V) x * Real.exp (-φ x) := by
    unfold rotate
    simp [Complex.inner,weightedLaplacian,V]
    ring
  have he' (x : X) : g.inner x (dbar K c d x) (dbar K a b x) * Real.exp (-φ x) =
      mvfderiv Iᵣ c x (V x) * Real.exp (-φ x) -
        mvfderiv Iᵣ d x (K.rotate V x) * Real.exp (-φ x) := by
    change g.inner x (D.gradient c x + K.J x (D.gradient d x)) (V x) * _ = _
    rw [map_add,add_apply,K.skew,D.inner_gradient,D.inner_gradient,rotate]
    ring
  simp_rw [he,he']
  rw [integral_sub (integrable_mul_adjoint D hφ hc hV ht)
      (integrable_mul_adjoint D hφ hd hJ hj),
    integral_mul_adjoint D hc hφ hV ht,integral_mul_adjoint D hd hφ hJ hj,
    integral_sub (integrable_paired g hφ hc hV ht) (integrable_paired g hφ hd hJ hj)]

theorem pairing_estimate {φ a b ψ : X → ℝ} {M : ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hψ : ContMDiff Iᵣ R ∞ ψ) (cψ : HasCompactSupport ψ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, planeEnergy K ψ x v * Real.exp (-φ x) ≤ M * K.planeTrace φ x v) :
    (∫ x, ψ x * (weightedLaplacian K φ a b x).re * Real.exp (-φ x) ∂g.volumeMeasure)^2 +
    (∫ x, ψ x * (weightedLaplacian K φ a b x).im * Real.exp (-φ x) ∂g.volumeMeasure)^2 ≤
      g.volumeMeasure.real (tsupport ψ) * M *
        ∫ x, ‖weightedLaplacian K φ a b x‖^2 * Real.exp (-φ x) ∂g.volumeMeasure := by
  let V := dbar K a b
  let L := weightedLaplacian K φ a b
  let f := fun x => mvfderiv Iᵣ ψ x (V x) * Real.exp (-φ x)
  let h := fun x => mvfderiv Iᵣ ψ x (K.rotate V x) * Real.exp (-φ x)
  have hV := dbar_smooth K ha hb
  have ht := dbar_support K ca cb
  have hJ := rotate_smooth K hV
  have hj := rotate_support K ht
  have h₁ (x) : ψ x * (L x).re * Real.exp (-φ x) =
      ψ x * adjoint D φ V x * Real.exp (-φ x) := by simp [L,weightedLaplacian,V]
  have h₂ (x) : ψ x * (L x).im * Real.exp (-φ x) =
      -(ψ x * adjoint D φ (K.rotate V) x * Real.exp (-φ x)) := by
    unfold rotate
    simp [L,weightedLaplacian,V]
  change (∫ x, ψ x * (L x).re * Real.exp (-φ x) ∂g.volumeMeasure)^2 +
    (∫ x, ψ x * (L x).im * Real.exp (-φ x) ∂g.volumeMeasure)^2 ≤ _
  simp_rw [h₁,h₂,integral_neg,neg_sq]
  rw [integral_mul_adjoint D hψ hφ hV ht,integral_mul_adjoint D hψ hφ hJ hj]
  have hf := integrable_paired_square D hφ hψ hV cψ
  have hh := integrable_paired_square D hφ hψ hJ cψ
  have hz {x : X} (hx : x ∉ tsupport ψ) (v : TangentSpace Iᵣ x) :
      mvfderiv Iᵣ ψ x v * Real.exp (-φ x) = 0 := by
    rw [← D.inner_gradient,D.gradient_eq_zero_of_notMem_tsupport hx,map_zero]
    exact zero_mul _
  have hv := cψ.isCompact.measure_lt_top (μ := g.volumeMeasure)
  have hp := add_le_add
    (integral_square_le hv.ne (integrable_paired g hφ hψ hV ht) hf (fun _ hx => hz hx _))
    (integral_square_le hv.ne (integrable_paired g hφ hψ hJ hj) hh (fun _ hx => hz hx _))
  rw [← mul_add,← integral_add hf hh] at hp
  apply hp.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left (basic_estimate K hφ ha hb ca cb hr) hM)
  rw [← integral_const_mul]
  refine integral_mono (hf.add hh) ((integrable_levi_weight K hφ hV ht).const_mul M) ?_
  intro x
  change f x ^ 2 + h x ^ 2 ≤ M * (K.planeTrace φ x (V x) * Real.exp (-φ x))
  unfold f h rotate
  rw [mul_pow,mul_pow,← add_mul,pow_two (Real.exp _),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he x (V x)) (Real.exp_pos _).le

theorem pairing_estimate_re {φ a b ψ : X → ℝ} {M : ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hψ : ContMDiff Iᵣ R ∞ ψ) (cψ : HasCompactSupport ψ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, planeEnergy K ψ x v * Real.exp (-φ x) ≤ M * K.planeTrace φ x v) :
    (∫ x, ψ x * (weightedLaplacian K φ a b x).re * Real.exp (-φ x) ∂g.volumeMeasure)^2 ≤
      g.volumeMeasure.real (tsupport ψ) * M *
        ∫ x, ‖weightedLaplacian K φ a b x‖^2 * Real.exp (-φ x) ∂g.volumeMeasure := by
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (pairing_estimate K hφ hψ cψ ha hb ca cb hr hM he)

theorem pairing_estimate_inner {φ a b ψ : X → ℝ} {M : ℝ}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hψ : ContMDiff Iᵣ R ∞ ψ) (cψ : HasCompactSupport ψ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (ca : HasCompactSupport a) (cb : HasCompactSupport b)
    (hr : ∀ x v, 0 ≤ D.ricci x v v) (hM : 0 ≤ M)
    (he : ∀ x v, planeEnergy K ψ x v * Real.exp (-φ x) ≤ M * K.planeTrace φ x v) :
    (∫ x, ⟪(ψ x : ℂ),weightedLaplacian K φ a b x⟫_ℝ * Real.exp (-φ x) ∂g.volumeMeasure)^2 ≤
      g.volumeMeasure.real (tsupport ψ) * M *
        ∫ x, ‖weightedLaplacian K φ a b x‖^2 * Real.exp (-φ x) ∂g.volumeMeasure := by
  simpa only [Complex.inner,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,mul_comm (ψ _)] using
    pairing_estimate_re K hφ hψ cψ ha hb ca cb hr hM he

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
