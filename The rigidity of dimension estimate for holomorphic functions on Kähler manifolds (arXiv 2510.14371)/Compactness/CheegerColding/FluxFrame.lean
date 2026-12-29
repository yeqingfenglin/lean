import CheegerColding.FluxError

/-!
# Flux for a frame orthonormal at a single point

The gradient basis at the center gives an exact sum of squares
identity for the initial velocity. There is no constant loss in the
leading term, which is essential when summing over all scales.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

def frameBasis (g : RiemannianMetric (m+1) X) (p : X) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    OrthonormalBasis (Fin (m+1)) ℝ (TangentSpace (𝓡 (m+1)) p) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 (m+1)) p) = m+1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (m+1))) = m+1
    simp
  exact (g.orthonormalBasis p).reindex (finCongr hdim)

/-- A tuple of harmonic functions on a ball with a common Hessian
majorant and gradients normalized at the center only. -/
structure HarmonicFrame (D : LeviCivitaData g) (p : X) (R M : ℝ)
    (E : X → ℝ) (u : Fin (m+1) → X → ℝ) : Prop where
  smooth : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)
  compact : ∀ i, HasCompactSupport (u i)
  harmonic : ∀ i, ∀ y ∈ ball p R, D.laplacian (u i) y = 0
  basis : ∀ i, D.gradient (u i) p = frameBasis g p i
  lip : ∀ i, ∀ y ∈ ball p R, g.tangentNorm y (D.gradient (u i) y) ≤ M
  hess : ∀ i, ∀ y ∈ ball p R, Real.sqrt (hessianSq D (u i) y) ≤ E y

variable {D : LeviCivitaData g} {p x : X} {R M s : ℝ} {E : X → ℝ} {u : Fin (m+1) → X → ℝ}
  {γ : ℝ → X}

theorem HarmonicFrame.energy_one (F : HarmonicFrame D p R M E u) (i : Fin (m+1)) :
    energy D (u i) p = 1 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [energy,F.basis]
  change inner ℝ (frameBasis g p i) (frameBasis g p i) = 1
  rw [real_inner_self_eq_norm_sq,(frameBasis g p).norm_eq_one,one_pow]

theorem HarmonicFrame.directional_sum (F : HarmonicFrame D p R M E u)
    (y : X) (hy : y = p) (v : TangentSpace (𝓡 (m+1)) y) :
    ∑ i, (mvfderiv (𝓡 (m+1)) (u i) y v)^2 = (g.tangentNorm y v)^2 := by
  subst y
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change _ = ‖v‖^2
  rw [← real_inner_self_eq_norm_sq,← (frameBasis g p).sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [← D.inner_gradient,F.basis,pow_two]
  change inner ℝ (frameBasis g p i) v * inner ℝ (frameBasis g p i) v = _
  rw [real_inner_comm v]

theorem HarmonicFrame.initial_sum (F : HarmonicFrame D p R M E u)
    (h : SmoothSegment g p x γ) :
    ∑ i, (deriv (u i ∘ γ) 0)^2 = dist p x ^ 2 := by
  have ht : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ (i) := (h.chain_deriv ht (((F.smooth i) _).mdifferentiableAt (by simp))).deriv
  simp_rw [h₁]
  rw [F.directional_sum _ h.start,h.speed 0 ht]

theorem HarmonicFrame.frozen_flux (F : HarmonicFrame D p R M E u)
    (h : SmoothSegment g p x γ) (hs : 0 < s) (hx : dist p x < s) (hx' : dist p x ≠ s/2) :
    ∑ i, (fluxCut (m+1) s (dist p x) +
      deriv (fluxCut (m+1) s) (dist p x) * ((deriv (u i ∘ γ) 0)^2 / dist p x)) =
      ((m+1:ℕ):ℝ) * (ballWeight (m+1) (s/2) (dist p x) - ballWeight (m+1) s (dist p x)) := by
  have he : dist p x ^ 2 / dist p x = dist p x := by
    by_cases h₀ : dist p x = 0
    · simp [h₀]
    field_simp
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_div,F.initial_sum h,he,mul_comm (deriv _ _)]
  exact (fluxCut_deriv _ hs hx.ne hx').2.1

variable [ConnectedSpace X]

theorem HarmonicFrame.pointwise (F : HarmonicFrame D p R M E u)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : 0 < s) (hsR : s ≤ R) (hx : dist p x < s) (hx' : dist p x ≠ s/2)
    (hpx : RegularRay g p x) (hM : 0 ≤ M) (he : Continuous E) (hn : ∀ y, 0 ≤ E y) :
    ((m+1:ℕ):ℝ) * (ballWeight (m+1) (s/2) (dist p x) - ballWeight (m+1) s (dist p x)) -
        ∑ i, fluxForm D p (u i) s x ≤
      ((m+1:ℕ):ℝ) * (fluxConstant (m+1) M * (s / s^(m+1)) *
        (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal) := by
  obtain ⟨γ,hγ⟩ := smoothSegment_of_complete hc hd p x
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : γ t ∈ ball p R := by
    rw [mem_ball,dist_comm,(hγ.legs t ht).1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt (hx.trans_le hsR)
  rw [← F.frozen_flux hγ hs hx hx',← Finset.sum_sub_distrib]
  have ha (i) := hγ.flux_error hpx D hd (F.smooth i) hs hx hx' hM he hn (F.energy_one i)
    (fun t ht => F.lip i _ (hmem t ht)) (fun t ht => F.hess i _ (hmem t ht))
  calc
    _ ≤ ∑ _i : Fin (m+1), (fluxConstant (m+1) M * (s / s^(m+1)) *
        (timeCost (fun z => ENNReal.ofReal (E z)) p x).toReal) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← neg_sub]
      exact (neg_le_abs _).trans (ha i)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end CheegerColding
