import KahlerRigidity.Deck
import KahlerRigidity.Liouville
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The flat covering argument in Theorem 3.3

We use the sup norm in coordinates. The metric on the base only needs
uniform local two-sided comparisons with the covering coordinates, allowing
for a change of norm. Analyticity is required for the pulled-back functions
and the holomorphic coordinate changes between sheets. Covering theory
supplies the lifts and uniqueness. Liouville's theorem on translation differences
makes each change of sheet affine.
-/
noncomputable section
open MvPolynomial
open scoped Topology NNReal
namespace KahlerRigidity
variable {σ : Type*} [Fintype σ]

variable {Y : Type*} [MetricSpace Y] {π : (σ → ℂ) → Y}

/-- A single constant is allowed for both directions of the local comparison. -/
def LocalMetricBounds (π : (σ → ℂ) → Y) (K : ℝ≥0) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U,
    dist (π a) (π b) ≤ K * dist a b ∧ dist a b ≤ K * dist (π a) (π b)

/-- The affine part of Theorem 2.8 for the lifts that occur in the proof.
We do not need to identify the unitary group. -/
theorem affine_of_holomorphic_lift {K : ℝ≥0} (hb : LocalMetricBounds π K)
    {τ : (σ → ℂ) → (σ → ℂ)} (hτ : π ∘ τ = π)
    (hd : Differentiable ℂ τ) :
    ∃ A : (σ → ℂ) →ₗ[ℂ] (σ → ℂ), ∀ x, τ x = A x + τ 0 := by
  have hbound (x) : ‖fderiv ℂ τ x‖₊ ≤ K*K := by
    change ‖fderiv ℂ τ x‖ ≤ (↑(K*K) : ℝ)
    obtain ⟨U, hU, hu⟩ := hb x
    obtain ⟨V, hV, hv⟩ := hb (τ x)
    apply (hd x).hasFDerivAt.le_of_lipschitzOn
      (Filter.inter_mem hU (hd.continuous.continuousAt.preimage_mem_nhds hV))
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha' b hb'
    have ht := (hv _ ha'.2 _ hb'.2).2
    have he (z) : π (τ z) = π z := congrFun hτ z
    rw [he, he] at ht
    rw [NNReal.coe_mul, mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (hu _ ha'.1 _ hb'.1).1 K.coe_nonneg)
  have hl := lipschitzWith_of_nnnorm_fderiv_le hd hbound
  have hder (x) : fderiv ℂ τ x = fderiv ℂ τ 0 := by
    let g := fun z => τ (z + x) - τ z
    have hg : Differentiable ℂ g :=
      (hd.comp (differentiable_id.add (differentiable_const x))).sub hd
    have hb' : Bornology.IsBounded (Set.range g) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨↑(K*K) * ‖x‖, ?_⟩
      rintro _ ⟨z,rfl⟩
      unfold g
      rw [← dist_eq_norm]
      simpa only [dist_eq_norm, add_sub_cancel_left] using hl.dist_le_mul (z+x) z
    have he : τ ∘ (fun z => z + x) = (fun z => τ z + g 0) := by
      funext z
      have h := hg.apply_eq_apply_of_bounded hb' z 0
      unfold g at h
      exact sub_eq_iff_eq_add'.mp h
    have h₁ := (hd ((0:σ → ℂ) + x)).hasFDerivAt.comp (0 : σ → ℂ)
      ((hasFDerivAt_id (𝕜 := ℂ) _).add_const x)
    have h₂ := (hd 0).hasFDerivAt.add_const (g 0)
    rw [← he] at h₂
    simpa using h₁.unique h₂
  let A := fderiv ℂ τ 0
  have h : τ = fun x => A x + τ 0 := by
    apply eq_of_fderiv_eq hd (A.differentiable.add (differentiable_const _)) _ 0 (by simp)
    intro x
    change fderiv ℂ τ x = fderiv ℂ (fun y => A y + τ 0) x
    rw [(A.hasFDerivAt.add_const _).fderiv]
    exact hder x
  exact ⟨A.toLinearMap, congrFun h⟩

/-- Lifting a function of polynomial growth under a Lipschitz covering
allows the two spaces to use different norms. -/
theorem growth_under_lipschitz {f : Y → ℂ} {d : ℕ} (hf : HasGrowth (π 0) d f)
    {K : ℝ≥0} (hl : LipschitzWith K π) : HasGrowth 0 d (f ∘ π) := by
  obtain ⟨M,hM,h⟩ := hf
  refine ⟨M * (1 + K : ℝ)^d, by positivity, fun z => (h (π z)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hM
  apply pow_le_pow_left₀ (by positivity)
  have hk := K.coe_nonneg
  nlinarith [dist_nonneg (x := (0:σ → ℂ)) (y := z), hl.dist_le_mul 0 z]

/-- Sufficiently many independent polynomial-growth functions force the
covering to have singleton fibres. -/
theorem flat_cover_injective (hcov : IsCoveringMap π) (hs : Function.Surjective π)
    {K : ℝ≥0} (hb : LocalMetricBounds π K) (hl : LipschitzWith K π)
    (htr : ∀ τ : (σ → ℂ) → (σ → ℂ), Continuous τ → π ∘ τ = π →
      Differentiable ℂ τ)
    {d : ℕ} (hd : 0 < d) (V : Submodule ℂ (Y → ℂ))
    (ha : ∀ f ∈ V, AnalyticOnNhd ℂ (f ∘ π) Set.univ)
    (hg : ∀ f ∈ V, HasGrowth (π 0) d f)
    (hdim : (Fintype.card σ + d).choose d - (Fintype.card σ + d - 1).choose (d-1) + 1
      ≤ Module.finrank ℂ V) :
    Function.Injective π := by
  choose P hdeg he using fun f : V =>
    polynomial_of_growth (ha f.val f.property) (growth_under_lipschitz (hg _ f.property) hl)
  let F : V →ₗ[ℂ] MvPolynomial σ ℂ := {
    toFun := P
    map_add' := by
      intro a b
      apply MvPolynomial.funext
      intro z
      rw [map_add, he, he, he]
      rfl
    map_smul' := by
      intro c a
      apply MvPolynomial.funext
      intro z
      rw [smul_eq_C_mul, map_mul, eval_C, he, he]
      rfl }
  have hi : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext y
    obtain ⟨x,rfl⟩ := hs y
    exact (he f x).symm.trans ((congrArg (eval x) h).trans (he g x))
  intro x y hxy
  obtain ⟨τ,⟨ht,hτ⟩,_⟩ := hcov.existsUnique_continuousMap_lifts ⟨π,hcov.continuous⟩
    x y hxy.symm
  change π ∘ ⇑τ = π at hτ
  obtain ⟨A,hA⟩ := affine_of_holomorphic_lift hb hτ (htr _ τ.continuous hτ)
  by_contra hn
  have hf (z) : A z + τ 0 ≠ z := by
    intro h
    have hf' : ⇑τ = id := hcov.eq_of_comp_eq τ.continuous continuous_id hτ z ((hA z).trans h)
    exact hn ((congrFun hf' x).symm.trans ht)
  have hb' : ∀ p ∈ F.range, p.totalDegree ≤ d := by
    rintro _ ⟨a,rfl⟩
    exact hdeg a
  have hv : ∀ p ∈ F.range, ∀ z, eval (A z + τ 0) p = eval z p := by
    rintro _ ⟨a,rfl⟩ z
    change eval (A z + τ 0) (P a) = eval z (P a)
    rw [he, he, ← hA]
    exact congrArg a.val (congrFun hτ z)
  have h := affine_deck_bound hd F.range hb' A (τ 0) hf hv
  rw [LinearMap.finrank_range_of_inj hi] at h
  omega

/-- The simple connectedness conclusion of Theorem 3.3 in flat coordinates. -/
theorem flat_cover_simply_connected (hcov : IsCoveringMap π) (hs : Function.Surjective π)
    {K : ℝ≥0} (hb : LocalMetricBounds π K) (hl : LipschitzWith K π)
    (htr : ∀ τ : (σ → ℂ) → (σ → ℂ), Continuous τ → π ∘ τ = π →
      Differentiable ℂ τ)
    {d : ℕ} (hd : 0 < d) (V : Submodule ℂ (Y → ℂ))
    (ha : ∀ f ∈ V, AnalyticOnNhd ℂ (f ∘ π) Set.univ)
    (hg : ∀ f ∈ V, HasGrowth (π 0) d f)
    (hdim : (Fintype.card σ + d).choose d - (Fintype.card σ + d - 1).choose (d-1) + 1
      ≤ Module.finrank ℂ V) : SimplyConnectedSpace Y := by
  have hi := flat_cover_injective hcov hs hb hl htr hd V ha hg hdim
  let e := Equiv.ofBijective π ⟨hi,hs⟩
  let t := e.toHomeomorphOfContinuousOpen hcov.continuous hcov.isOpenMap
  let : ContractibleSpace Y := t.symm.contractibleSpace
  infer_instance

end KahlerRigidity
