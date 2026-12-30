import KahlerRigidity.NullSpan

/-!
# A homogeneous polynomial peaking on a prescribed complex line

The power of a norm-one complex linear functional attains its norm only
on its distinguished complex line. All vectors on a zero holomorphic
sectional curvature line have zero holomorphic sectional curvature.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT MvPolynomial
open scoped Manifold ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {Y : Type*} [MetricSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  {g : RiemannianMetric m Y} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : Y}

local notation "T" => TangentSpace (𝓡 m)
local notation "E" => (Fin n → ℂ)

theorem null_line {u : T p} (hu : u ≠ 0)
    (h : D.sectionalCurvature p u (K.J p u) = 0) (a b : ℝ) :
    let v := a • u + b • K.J p u
    D.sectionalCurvature p v (K.J p v) = 0 := by
  rw [K.sectional_J] at h
  have h₀ : D.curvatureTensor p (K.J p u) u (K.J p u) u = 0 :=
    (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero 2 (g.pos p u hu).ne')
  have h₁ : D.curvatureTensor p (K.J p u) u u (K.J p u) = 0 := by
    rw [D.curvatureTensor_swap_last,h₀,neg_zero]
  have h₂ : D.curvatureTensor p u (K.J p u) u (K.J p u) = 0 := by
    rw [D.curvatureTensor_swap_first,h₁,neg_zero]
  have h₃ : D.curvatureTensor p u (K.J p u) (K.J p u) u = 0 := by
    rw [D.curvatureTensor_swap_first,h₀,neg_zero]
  intro v
  rw [K.sectional_J]
  suffices D.curvatureTensor p (K.J p v) v (K.J p v) v = 0 from
    div_eq_zero_iff.mpr (Or.inl this)
  have hv : K.J p v = a • K.J p u + (-b) • u := by
    unfold v
    rw [map_add, map_smul, map_smul, K.sq,smul_neg,neg_smul]
  rw [hv]
  simp only [v, D.curvatureTensor_add_first, D.curvatureTensor_add_second,
    D.curvatureTensor_add_third,D.curvatureTensor_add_last,
    D.curvatureTensor_smul_first,D.curvatureTensor_smul_second,
    D.curvatureTensor_smul_third,D.curvatureTensor_smul_last,
    D.curvatureTensor_zero_first,D.curvatureTensor_zero_last,h₀,h₁,h₂,h₃,mul_zero,add_zero]

def pairing (w v : T p) : ℂ :=
  ⟨g.inner p w v, g.inner p (K.J p w) v⟩

theorem null_of_peak {w u : T p} (hw : g.inner p w w = 1)
    (hu : g.inner p u u = 1) (hκ : D.sectionalCurvature p u (K.J p u) = 0)
    (h : 1 ≤ ‖K.pairing w u‖) : D.sectionalCurvature p w (K.J p w) = 0 := by
  let a := g.inner p u w
  let b := g.inner p (K.J p u) w
  have hab : 1 ≤ a^2 + b^2 := by
    have hsq : 1 ≤ ‖K.pairing w u‖ ^ 2 := one_le_pow₀ h
    rw [Complex.sq_norm,Complex.normSq_apply] at hsq
    change 1 ≤ g.inner p w u * g.inner p w u +
      g.inner p (K.J p w) u * g.inner p (K.J p w) u at hsq
    rw [g.symm p w u, K.skew,g.symm p w (K.J p u),neg_mul_neg] at hsq
    simpa only [a,b,pow_two] using hsq
  have hne : u ≠ 0 := by
    intro he
    rw [he] at hu
    simp at hu
  have hort : g.inner p u (K.J p u) = 0 := by
    have hk := K.skew p u u
    rw [g.symm p (K.J p u) u] at hk
    linarith
  have he : w = a • u + b • K.J p u := by
    by_contra hh
    have hpos := g.pos p _ (sub_ne_zero.mpr hh)
    simp only [map_sub,sub_apply,map_add,add_apply,map_smul,smul_apply,
      smul_eq_mul,g.symm p w u,g.symm p w (K.J p u),g.symm p (K.J p u) u,hort,
      K.isometry,hw,hu] at hpos
    dsimp [a,b] at *
    nlinarith
  rw [he]
  exact K.null_line hne hκ a b

private def dualForm (B : E ≃ₗ[ℝ] T p) (hB : ∀ z, B (Complex.I • z) = K.J p (B z))
    (w : T p) : E →ₗ[ℂ] ℂ where
  toFun z := K.pairing w (B z)
  map_add' x y := by
    apply Complex.ext <;> simp [pairing]
  map_smul' a z := by
    have h : B (a • z) = a.re • B z + a.im • K.J p (B z) := by
      conv_lhs => rw [← Complex.re_add_im a,add_smul,mul_smul,Complex.coe_smul,
        Complex.coe_smul,map_add,map_smul,map_smul,hB]
    change K.pairing w (B (a • z)) = a * K.pairing w (B z)
    rw [h]
    apply Complex.ext <;>
      simp only [pairing, map_add, map_smul, smul_eq_mul,Complex.mul_re,Complex.mul_im,
        K.isometry,K.skew p w (B z)]
    ring

private theorem linear_polynomial (ℓ : E →ₗ[ℂ] ℂ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, Q.IsHomogeneous 1 ∧ ∀ z : E, eval z Q = ℓ z := by
  let b := Pi.basisFun ℂ (Fin n)
  refine ⟨∑ i, X i * C (ℓ (b i)), IsHomogeneous.sum _ _ 1
    (fun i _ => (isHomogeneous_X ℂ i).mul (isHomogeneous_C _ _)),fun z => ?_⟩
  have h := congrArg ℓ (b.sum_repr z)
  simpa [b, map_sum, map_smul, smul_eq_mul] using h

theorem peaking_power (hdim : m = 2*n) (L : T p →L[ℝ] E)
    (hJ : ∀ v, L (K.J p v) = Complex.I • L v) (hs : Function.Surjective L)
    (w : T p) (hw : g.inner p w w = 1) {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous d ∧ P ≠ 0 ∧ eval (L w) P = 1 ∧
      ∀ u : T p, g.inner p u u = 1 → D.sectionalCurvature p u (K.J p u) = 0 →
        1 ≤ ‖eval (L u) P‖ → D.sectionalCurvature p w (K.J p w) = 0 := by
  let : FiniteDimensional ℝ (T p) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : Y → Type _) p
  have hfin : Module.finrank ℝ (T p) = Module.finrank ℝ E := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = _
    simp [finrank_euclideanSpace,Module.finrank_pi_fintype,
      Complex.finrank_real_complex,hdim,mul_comm]
  let A := LinearEquiv.ofBijective L.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hs,hs⟩
  have hB (z : E) : A.symm (Complex.I • z) = K.J p (A.symm z) := by
    apply A.injective
    rw [A.apply_symm_apply, show A (K.J p (A.symm z)) =
      Complex.I • A (A.symm z) from hJ _,A.apply_symm_apply]
  obtain ⟨Q,hQ,hval⟩ := linear_polynomial (K.dualForm A.symm hB w)
  have he (u : T p) : eval (L u) Q = K.pairing w u := by
    rw [hval]
    change K.pairing w (A.symm (A u)) = _
    rw [A.symm_apply_apply]
  have h₁ : eval (L w) (Q ^ d) = 1 := by
    have hort : g.inner p (K.J p w) w = 0 := by
      have hk := K.skew p w w
      rw [g.symm p w (K.J p w)] at hk
      linarith
    rw [map_pow,he,show K.pairing w w = 1 by apply Complex.ext <;> simp [pairing,hw,hort],
      one_pow]
  refine ⟨Q ^ d,by simpa using hQ.pow d,fun h => ?_,h₁,?_⟩
  · rw [h,map_zero] at h₁
    exact zero_ne_one h₁
  intro u hu hκ h
  rw [map_pow,he,norm_pow] at h
  refine K.null_of_peak hw hu hκ (le_of_not_gt fun hh => ?_)
  exact (pow_lt_one₀ (norm_nonneg _) hh (show d ≠ 0 by omega)).not_ge h

end KahlerRigidity.Liu.ParallelComplexStructure
