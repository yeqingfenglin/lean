import KahlerRigidity.FiniteFibersWeight

/-!
# Logarithmic cofactor tests

The polar weight for one coordinate is multiplied by all the
complementary area factors. Their derivatives disappear from the
Piola tests. A single square completion then controls the full
projective volume by the complementary projective volume.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "TX" => TangentSpace (𝓡 m)
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

open scoped ComplexConjugate
open Equiv


open private weighted_inequality logFactor logFactor_smooth logFactor_deriv derivative_denom
  from KahlerRigidity.FiniteFibersProjective

private theorem scaled_inequality (x : X) (U V A : TX x)
    (hv : g.inner x V V = g.inner x U U) (ho : g.inner x U V = 0)
    (G B : ℝ) (hb : 0 ≤ B) (hu : g.inner x U U = G * B)
    (hz : U = 0 → G = 0)
    (a b t M s : ℝ) (ht : 0 ≤ t) (hs : s ≠ 0 → t ≤ M)
    (h : ℝ) (hh : h = 1 + a*a + b*b) :
    let q := (M+t)/h
    let q' := (1-(M+t))/h^2
    2*M*(s^2*(G/h^2)) ≤
      (q*a*(2*s*g.inner x A U) + s^2*((q'*(2*a*G))*a + q*G)) +
      (q*b*(2*s*g.inner x A V) + s^2*((q'*(2*b*G))*b + q*G)) +
      (2*M^2)*(g.inner x A A * B) := by
  have hw := weighted_inequality (g := g) x U V (B • A) hv ho a b t M s ht hs h hh
  rcases hb.eq_or_lt with he | hp
  · have h₁ : U = 0 := by
      by_contra hn
      exact (g.pos x _ hn).ne (hu.trans (by rw [← he,mul_zero])).symm
    have h₂ : V = 0 := by
      by_contra hn
      exact (g.pos x _ hn).ne (hv.trans (by simp [h₁])).symm
    simp [hz h₁,h₁,h₂,← he]
  dsimp only at hw ⊢
  simp only [map_smul,smul_apply,smul_eq_mul,hu] at hw
  apply le_of_mul_le_mul_left _ hp
  linear_combination hw

variable {H : X → Fin (n+1) → ℂ}

private def minorTest (D : LeviCivitaData g) (H : X → Fin (n+1) → ℂ)
    (i : Fin (n+1)) (M : ℝ) (η : X → ℝ) (l : Fin (n+1) ⊕ Fin (n+1)) (ζ : ℂ) (x : X) :
    ℝ :=
  mvfderiv Iᵣ (fun y => (η y * η y) *
    ((targetWeight ∘ omitComponent H i) y *
      ((logFactor M ∘ projectiveDenom H i) y * parts H l y))) x (cofactor D H i ζ x)

private theorem minorTest_eq (hf : HolomorphicTuple K H) (i : Fin (n+1)) (M : ℝ)
    {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η) (x : X) (l : Fin (n+1) ⊕ Fin (n+1)) (ζ : ℂ) :
    let h := projectiveDenom H i x
    let q := (M + Real.log h) / h
    let q' := (1 - (M + Real.log h)) / h^2
    let U := cofactor D H i ζ x
    minorTest D H i M η l ζ x =
      targetWeight (omitComponent H i x) * (q * parts H l x * (2*η x*g.inner x (D.gradient η x) U) +
        (η x)^2 * ((q' * mvfderiv Iᵣ (projectiveDenom H i) x U) * parts H l x +
          q * g.inner x (frame D H l x) U)) := by
  intro h q q' U
  have he := (hη x).mdifferentiableAt (by simp)
  have hq := (logFactor_smooth K hf i M x).mdifferentiableAt (by simp)
  have ha := (parts_smooth K hf l x).mdifferentiableAt (by simp)
  have ht := ((omit_weight K hf i).1 x).mdifferentiableAt (by simp)
  have hd (v : TX x) : mvfderiv Iᵣ (logFactor M ∘ projectiveDenom H i) x v =
      q' * mvfderiv Iᵣ (projectiveDenom H i) x v := by
    have hw := logFactor_deriv (projectiveDenom_pos H i x) M
    rw [← D.inner_gradient,D.gradient_comp
      ((projectiveDenom_smooth K hf i x).mdifferentiableAt (by simp))
      hw.differentiableAt,hw.deriv,map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
  have ha' (v : TX x) : mvfderiv Iᵣ (parts H l) x v = g.inner x (frame D H l x) v :=
    (D.inner_gradient _ _ _).symm
  unfold minorTest
  have he₂ : MDifferentiableAt Iᵣ R (fun y => η y * η y) x := he.mul he
  have hf₂ : MDifferentiableAt Iᵣ R
      (fun y => (logFactor M ∘ projectiveDenom H i) y * parts H l y) x := hq.mul ha
  have hf₃ : MDifferentiableAt Iᵣ R
      (fun y => (targetWeight ∘ omitComponent H i) y *
        ((logFactor M ∘ projectiveDenom H i) y * parts H l y)) x := ht.mul hf₂
  rw [mvfderiv_fun_mul he₂ hf₃,mvfderiv_fun_mul he he,
    mvfderiv_fun_mul ht hf₂,mvfderiv_fun_mul hq ha]
  have hz : mvfderiv Iᵣ (targetWeight ∘ omitComponent H i) x U = 0 :=
    (omit_weight K hf i).2 x ζ
  simp only [add_apply,smul_apply,smul_eq_mul,hd,ha',hz,
    show (logFactor M ∘ projectiveDenom H i) x = q from rfl,← D.inner_gradient η,
    show cofactor D H i ζ x = U from rfl]
  simp only [Function.comp_apply]
  ring

private theorem minorTest_lower (hf : HolomorphicTuple K H) (i : Fin (n+1))
    {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η) {M : ℝ} (x : X)
    (hm : η x ≠ 0 → Real.log (projectiveDenom H i x) ≤ M) :
    2*M*((η x)^2*weightedVolume D H x) ≤
      minorTest D H i M η (Sum.inl i) 1 x + minorTest D H i M η (Sum.inr i) Complex.I x +
      (2*M^2)*(g.inner x (D.gradient η x) (D.gradient η x) * weightedVolume D (omitComponent H i) x) := by
  let U := cofactor D H i 1 x
  let V := cofactor D H i Complex.I x
  have hV : K.J x U = V := cofactor_rotate K hf x i
  have hv : g.inner x V V = g.inner x U U := by rw [← hV,K.isometry]
  have ho : g.inner x U V = 0 := by rw [← hV,K.inner_rotate_self]
  have hu : g.inner x U U = complexVolume D H x * complexVolume D (omitComponent H i) x := by
    simpa only [norm_one,one_pow,one_mul] using cofactor_norm_minor K hf x i 1
  have he : column H x U i = (complexVolume D H x : ℂ) := by
    rw [column_cofactor K hf,Pi.smul_apply,Pi.single_eq_same,Complex.real_smul,mul_one]
  have he' : column H x V i = (complexVolume D H x : ℂ) * Complex.I := by
    rw [column_cofactor K hf,Pi.smul_apply,Pi.single_eq_same,Complex.real_smul]
  have hz (h : U = 0) : complexVolume D H x = 0 := by
    rw [h,column,map_zero] at he
    exact Complex.ofReal_eq_zero.mp he.symm
  have ht : 0 ≤ Real.log (projectiveDenom H i x) :=
    Real.log_nonneg (by rw [projectiveDenom_eq]; exact le_add_of_nonneg_right (sq_nonneg _))
  have h := scaled_inequality (g := g) x U V (D.gradient η x) hv ho _ _
    (rowGram_det K (omit_holomorphic K hf i) x).1 hu hz
    (parts H (Sum.inl i) x) (parts H (Sum.inr i) x) _ M (η x) ht hm (projectiveDenom H i x) rfl
  rw [minorTest_eq K hf i M hη,minorTest_eq K hf i M hη,weightedVolume_split D H i]
  simp only [derivative_denom K hf,
    show cofactor D H i 1 x = U from rfl,show cofactor D H i Complex.I x = V from rfl,
    ← column_re_frame K hf _ U,← column_im_frame K hf _ U,
    ← column_re_frame K hf _ V,← column_im_frame K hf _ V,
    he,he',Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,
    neg_zero,mul_zero,zero_add,add_zero]
  rw [weightedVolume]
  dsimp only at h
  have hb := targetWeight_nonneg (omitComponent H i x)
  linear_combination (targetWeight (omitComponent H i x)) * h

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

theorem weighted_caccioppoli (hf : HolomorphicTuple K H) (i : Fin (n+1))
    {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η) (ht : HasCompactSupport η)
    {M : ℝ} (hp : 0 < M)
    (hm : ∀ x, η x ≠ 0 → Real.log (projectiveDenom H i x) ≤ M)
    {b : X → ℝ} (hi : Integrable b g.volumeMeasure)
    (hb : ∀ x, g.inner x (D.gradient η x) (D.gradient η x) *
      weightedVolume D (omitComponent H i) x ≤ b x) :
    (∫ x, (η x)^2 * weightedVolume D H x ∂g.volumeMeasure) ≤
      M * ∫ x, b x ∂g.volumeMeasure := by
  have h (l : Fin (n+1) ⊕ Fin (n+1)) (ζ : ℂ) :
      Integrable (minorTest D H i M η l ζ) g.volumeMeasure ∧
      (∫ x, minorTest D H i M η l ζ x ∂g.volumeMeasure) = 0 :=
    cofactor_piola K hf i ζ ((hη.mul hη).mul
      ((omit_weight K hf i).1.mul ((logFactor_smooth K hf i M).mul (parts_smooth K hf l))))
      ht.mul_right.mul_right
  have hρ : Integrable (fun x => (η x)^2 * weightedVolume D H x) g.volumeMeasure := by
    let _ := g.volumeMeasure_isLocallyFinite
    simp_rw [pow_two]
    exact ((hη.continuous.mul hη.continuous).mul
      (weightedVolume_continuous K hf)).integrable_of_hasCompactSupport ht.mul_right.mul_right
  obtain ⟨hu,hu'⟩ := h (Sum.inl i) 1
  obtain ⟨hv,hv'⟩ := h (Sum.inr i) Complex.I
  have huv : Integrable (fun x =>
      minorTest D H i M η (Sum.inl i) 1 x + minorTest D H i M η (Sum.inr i) Complex.I x)
      g.volumeMeasure := hu.add hv
  have hh := integral_mono (hρ.const_mul (2*M)) (huv.add (hi.const_mul (2*M^2)))
    (fun x => (minorTest_lower K hf i hη x (hm x)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hb x) (by positivity)) _))
  simp only [Pi.add_apply] at hh
  rw [integral_add huv (hi.const_mul _),integral_add hu hv,
    hu',hv',zero_add,zero_add,integral_const_mul,integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * M)
  exact hh.trans_eq (by ring)

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
