import KahlerRigidity.FiniteFibersPiola

/-!
# Projective energy of one coordinate

Testing the two harmonic components with the weight
`(M + log h) / h`, where `h = 1 + |f|²`, gives an upper bound linear
in the logarithmic height. This saves one factor of the logarithm over
a direct estimate of the energy of the logarithm itself.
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

private theorem ip_nonneg (x : X) (a : TX x) : 0 ≤ g.inner x a a := by
  by_cases h : a = 0
  · simp [h]
  exact (g.pos x a h).le

private theorem weighted_inequality (x : X) (U V A : TX x)
    (hv : g.inner x V V = g.inner x U U) (ho : g.inner x U V = 0)
    (a b t M s : ℝ) (ht : 0 ≤ t) (hs : s ≠ 0 → t ≤ M)
    (h : ℝ) (hh : h = 1 + a*a + b*b) :
    let q := (M+t)/h
    let q' := (1-(M+t))/h^2
    let G := g.inner x U U
    2*M*(s^2*(G/h^2)) ≤
      (q*a*(2*s*g.inner x A U) + s^2*((q'*(2*a*G))*a + q*G)) +
      (q*b*(2*s*g.inner x A V) + s^2*((q'*(2*b*G))*b + q*G)) +
      (2*M^2)*g.inner x A A := by
  intro q q' G
  have ha := ip_nonneg (g := g) x A
  have hg : 0 ≤ G := ip_nonneg (g := g) x U
  by_cases he : s = 0
  · simp only [he,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,zero_add]
    positivity
  have hpos : 0 < h := by rw [hh]; nlinarith [sq_nonneg a,sq_nonneg b]
  let Z := (s/h) • (a • U + b • V) + ((M+t)/2) • A
  have hz := ip_nonneg (g := g) x Z
  have hvo : g.inner x V U = 0 := (g.symm x V U).trans ho
  simp only [Z,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hv,ho,hvo,
    g.symm x U A,g.symm x V A] at hz
  have hb : 0 ≤ (2*M^2 - (M+t)^2/2)*g.inner x A A :=
    mul_nonneg (by nlinarith [sq_nonneg (M-t),hs he,mul_nonneg ht (sub_nonneg.mpr (hs he))]) ha
  have hc : 0 ≤ 2*s^2*t*G/h^2 := by positivity
  have hh' : h ≠ 0 := hpos.ne'
  dsimp only [q,q',G] at *
  subst h
  linear_combination (norm := skip) 2*hz + hb + hc
  field_simp
  ring_nf
  exact le_rfl

private def logFactor (M t : ℝ) : ℝ := (M + Real.log t) / t

private theorem logFactor_deriv {t : ℝ} (ht : 0 < t) (M : ℝ) :
    HasDerivAt (logFactor M) ((1-(M+Real.log t))/t^2) t := by
  have h := ((Real.hasDerivAt_log ht.ne').const_add M).div (hasDerivAt_id' t) ht.ne'
  simpa [logFactor,ht.ne'] using! h

def projectiveDenom (F : X → Fin n → ℂ) (j : Fin n) (x : X) : ℝ :=
  1 + parts F (Sum.inl j) x * parts F (Sum.inl j) x +
    parts F (Sum.inr j) x * parts F (Sum.inr j) x

omit [MetricSpace X] in
theorem projectiveDenom_eq (F : X → Fin n → ℂ) (j : Fin n) (x : X) :
    projectiveDenom F j x = 1 + ‖F x j‖^2 := by
  rw [projectiveDenom,add_assoc,← Complex.normSq_eq_norm_sq]
  rfl

omit [MetricSpace X] in
theorem projectiveDenom_pos (F : X → Fin n → ℂ) (j : Fin n) (x : X) :
    0 < projectiveDenom F j x := by rw [projectiveDenom_eq]; positivity

theorem projectiveDenom_smooth (hf : HolomorphicTuple K F) (j : Fin n) :
    ContMDiff Iᵣ R ∞ (projectiveDenom F j) := by
  have ha := parts_smooth K hf (Sum.inl j)
  have hb := parts_smooth K hf (Sum.inr j)
  exact (contMDiff_const.add (ha.mul ha)).add (hb.mul hb)

def projectiveDensity (D : LeviCivitaData g) (F : X → Fin n → ℂ) (j : Fin n) (x : X) : ℝ :=
  g.inner x (frame D F (Sum.inl j) x) (frame D F (Sum.inl j) x) / (projectiveDenom F j x)^2

theorem projectiveDensity_nonneg (D : LeviCivitaData g)
    (F : X → Fin n → ℂ) (j : Fin n) (x : X) : 0 ≤ projectiveDensity D F j x :=
  div_nonneg (ip_nonneg (g := g) _ _) (sq_nonneg _)

theorem projectiveDensity_continuous (hf : HolomorphicTuple K F) (j : Fin n) :
    Continuous (projectiveDensity D F j) := by
  have hv : ContMDiff Iᵣ R ∞
      (fun x => g.inner x (frame D F (Sum.inl j) x) (frame D F (Sum.inl j) x)) :=
    fun x => (inner_reg g (frame_smooth K hf x _) (frame_smooth K hf x _)).self_of_nhds
  exact hv.continuous.div ((projectiveDenom_smooth K hf j).continuous.pow _)
    (fun x => pow_ne_zero 2 (projectiveDenom_pos F j x).ne')

private theorem logFactor_smooth (hf : HolomorphicTuple K F) (j : Fin n) (M : ℝ) :
    ContMDiff Iᵣ R ∞ (logFactor M ∘ projectiveDenom F j) := by
  intro x
  have h := projectiveDenom_pos F j x
  exact ((contDiffAt_const.add (Real.contDiffAt_log.mpr h.ne')).div contDiffAt_id h.ne').comp_contMDiffAt
    (projectiveDenom_smooth K hf j x)

private theorem derivative_denom (hf : HolomorphicTuple K F) (j : Fin n) (x : X) (v : TX x) :
    mvfderiv Iᵣ (projectiveDenom F j) x v =
      2 * parts F (Sum.inl j) x * g.inner x (frame D F (Sum.inl j) x) v +
      2 * parts F (Sum.inr j) x * g.inner x (frame D F (Sum.inr j) x) v := by
  have ha := parts_smooth K hf (Sum.inl j)
  have hb := parts_smooth K hf (Sum.inr j)
  have h₁ := (ha x).mdifferentiableAt (by simp)
  have h₂ := (hb x).mdifferentiableAt (by simp)
  have h₃ : ContMDiff Iᵣ R ∞ (fun y => 1 + parts F (Sum.inl j) y * parts F (Sum.inl j) y) :=
    contMDiff_const.add (ha.mul ha)
  have h₄ : MDifferentiableAt Iᵣ R (fun y => (1:ℝ)) x := mdifferentiableAt_const
  have hm : MDifferentiableAt Iᵣ R (fun y => parts F (Sum.inl j) y * parts F (Sum.inl j) y) x := h₁.mul h₁
  have hn : MDifferentiableAt Iᵣ R (fun y => parts F (Sum.inr j) y * parts F (Sum.inr j) y) x := h₂.mul h₂
  unfold projectiveDenom frame
  rw [mvfderiv_fun_add ((h₃ x).mdifferentiableAt (by simp)) hn,
    mvfderiv_fun_add h₄ hm,mvfderiv_fun_mul h₁ h₁,mvfderiv_fun_mul h₂ h₂]
  simp only [mvfderiv_const,add_apply,smul_apply,smul_eq_mul,zero_apply,D.inner_gradient]
  ring

private def energyTest (D : LeviCivitaData g) (F : X → Fin n → ℂ)
    (j : Fin n) (M : ℝ) (η : X → ℝ) (i : Fin n ⊕ Fin n) (x : X) : ℝ :=
  let u := fun y => η y * η y
  let f := fun y => (logFactor M ∘ projectiveDenom F j) y * parts F i y
  f x * mvfderiv Iᵣ u x (frame D F i x) + u x * mvfderiv Iᵣ f x (frame D F i x)

private theorem energyTest_eq (hf : HolomorphicTuple K F) (j : Fin n) (M : ℝ)
    {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η) (x : X) (i : Idx) :
    let h := projectiveDenom F j x
    let q := (M + Real.log h) / h
    let q' := (1 - (M + Real.log h)) / h^2
    let U := frame D F i x
    energyTest D F j M η i x =
      q * parts F i x * (2*η x*g.inner x (D.gradient η x) U) +
        (η x)^2 * ((q' * mvfderiv Iᵣ (projectiveDenom F j) x U) * parts F i x +
          q * g.inner x U U) := by
  intro h q q' U
  have he := (hη x).mdifferentiableAt (by simp)
  have hq := (logFactor_smooth K hf j M x).mdifferentiableAt (by simp)
  have ha := (parts_smooth K hf i x).mdifferentiableAt (by simp)
  have hd (v : TX x) : mvfderiv Iᵣ (logFactor M ∘ projectiveDenom F j) x v =
      q' * mvfderiv Iᵣ (projectiveDenom F j) x v := by
    have hw := logFactor_deriv (projectiveDenom_pos F j x) M
    rw [← D.inner_gradient,D.gradient_comp
      ((projectiveDenom_smooth K hf j x).mdifferentiableAt (by simp))
      hw.differentiableAt,hw.deriv,map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
  have ha' (v : TX x) : mvfderiv Iᵣ (parts F i) x v = g.inner x U v := (D.inner_gradient _ _ _).symm
  unfold energyTest
  dsimp only
  rw [mvfderiv_fun_mul he he,mvfderiv_fun_mul hq ha]
  simp only [add_apply,smul_apply,smul_eq_mul,hd,ha',D.inner_gradient,
    show (logFactor M ∘ projectiveDenom F j) x = q from rfl,
    show frame D F i x = U from rfl]
  ring

private theorem test_lower (hf : HolomorphicTuple K F) (j : Fin n)
    {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η) {M : ℝ} (x : X)
    (hm : η x ≠ 0 → Real.log (projectiveDenom F j x) ≤ M) :
    2*M*((η x)^2*projectiveDensity D F j x) ≤
      energyTest D F j M η (Sum.inl j) x + energyTest D F j M η (Sum.inr j) x +
      (2*M^2)*g.inner x (D.gradient η x) (D.gradient η x) := by
  let U := frame D F (Sum.inl j) x
  let V := frame D F (Sum.inr j) x
  have hV : K.J x U = V := congrFun (frame_rotate K hf j) x
  have hv : g.inner x V V = g.inner x U U := by rw [← hV,K.isometry]
  have ho : g.inner x U V = 0 := by rw [← hV,K.inner_rotate_self]
  have ho' : g.inner x V U = 0 := (g.symm _ _ _).trans ho
  have ht : 0 ≤ Real.log (projectiveDenom F j x) :=
    Real.log_nonneg (by rw [projectiveDenom_eq]; exact le_add_of_nonneg_right (sq_nonneg _))
  rw [energyTest_eq K hf j M hη,energyTest_eq K hf j M hη]
  simp only [derivative_denom K hf,
    show frame D F (Sum.inl j) x = U from rfl,show frame D F (Sum.inr j) x = V from rfl,
    hv,ho,ho',mul_zero,zero_add,add_zero]
  exact weighted_inequality (g := g) x U V (D.gradient η x) hv ho
    (parts F (Sum.inl j) x) (parts F (Sum.inr j) x) _ M (η x) ht hm (projectiveDenom F j x) rfl

open private harmonic_product_integral from KahlerRigidity.FiniteFibersPiola

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

/-- The logarithmic Caccioppoli bound, expressed with a compactly
supported smooth cutoff and any integrable upper gradient cost. -/
theorem projective_caccioppoli (hf : HolomorphicTuple K F) (j : Fin n)
    {η : X → ℝ} (hη : ContMDiff Iᵣ R ∞ η) (ht : HasCompactSupport η)
    {M : ℝ} (hp : 0 < M)
    (hm : ∀ x, η x ≠ 0 → Real.log (projectiveDenom F j x) ≤ M)
    {b : X → ℝ} (hi : Integrable b g.volumeMeasure)
    (hb : ∀ x, g.inner x (D.gradient η x) (D.gradient η x) ≤ b x) :
    (∫ x, (η x)^2 * projectiveDensity D F j x ∂g.volumeMeasure) ≤
      M * ∫ x, b x ∂g.volumeMeasure := by
  have h (i : Idx) :
      Integrable (energyTest D F j M η i) g.volumeMeasure ∧
      (∫ x, energyTest D F j M η i x ∂g.volumeMeasure) = 0 :=
    harmonic_product_integral K hf i (hη.mul hη) ht.mul_right
      ((logFactor_smooth K hf j M).mul (parts_smooth K hf i))
  have hρ : Integrable (fun x => (η x)^2 * projectiveDensity D F j x) g.volumeMeasure := by
    let _ := g.volumeMeasure_isLocallyFinite
    simp_rw [pow_two]
    exact ((hη.continuous.mul hη.continuous).mul
      (projectiveDensity_continuous K hf j)).integrable_of_hasCompactSupport ht.mul_right.mul_right
  obtain ⟨hu,hu'⟩ := h (Sum.inl j)
  obtain ⟨hv,hv'⟩ := h (Sum.inr j)
  have huv : Integrable (fun x => energyTest D F j M η (Sum.inl j) x + energyTest D F j M η (Sum.inr j) x) g.volumeMeasure := hu.add hv
  have hh := integral_mono (hρ.const_mul (2*M)) (huv.add (hi.const_mul (2*M^2)))
    (fun x => (test_lower K hf j hη x (hm x)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hb x) (by positivity)) _))
  simp only [Pi.add_apply] at hh
  rw [integral_add huv (hi.const_mul _),integral_add hu hv,
    hu',hv',zero_add,zero_add,integral_const_mul,integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * M)
  exact hh.trans_eq (by ring)


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
