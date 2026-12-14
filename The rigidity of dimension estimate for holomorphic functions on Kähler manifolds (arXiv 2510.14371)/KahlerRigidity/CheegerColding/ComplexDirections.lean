import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Complex directions in a real plane

A real `k`-plane in a Hermitian `n`-space contains at least `k - n` independent
complex directions. This is the pointwise linear algebra in the Kähler
splitting argument. No convergence of tangent spaces is assumed here.
-/

noncomputable section

namespace KahlerRigidity.CheegerColding

open Module Complex
open scoped InnerProductSpace

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The maximal complex subspace of a real plane. -/
def complexPart (W : Submodule ℝ E) : Submodule ℂ E where
  carrier := {x | ∀ z : ℂ, z • x ∈ W}
  zero_mem' z := by simp
  add_mem' hx hy z := by rw [smul_add]; exact W.add_mem (hx z) (hy z)
  smul_mem' c _ hx z := by rw [smul_smul]; exact hx (z*c)

theorem mem_complexPart_iff {W : Submodule ℝ E} {x : E} :
    x ∈ complexPart W ↔ x ∈ W ∧ I • x ∈ W := by
  constructor
  · intro h
    exact ⟨by simpa using h 1, h I⟩
  · rintro ⟨hx, hi⟩ z
    rw [← re_add_im z, add_smul, mul_smul]
    exact W.add_mem (W.smul_mem z.re hx) (W.smul_mem z.im hi)

theorem complexPart_le (W : Submodule ℝ E) :
    (complexPart W).restrictScalars ℝ ≤ W :=
  fun _ hx => (mem_complexPart_iff.mp hx).1

/-- The complex part is the intersection with the image under the complex structure. -/
theorem complexPart_eq_inf (W : Submodule ℝ E) :
    (complexPart W).restrictScalars ℝ =
      W ⊓ W.map (((LinearEquiv.smulOfNeZero ℂ E I I_ne_zero).restrictScalars ℝ).toLinearMap) := by
  ext x
  change x ∈ complexPart W ↔ x ∈ W ∧ ∃ y ∈ W, I • y = x
  rw [mem_complexPart_iff]
  refine and_congr_right fun _ => ⟨fun h => ⟨-(I • x), W.neg_mem h, ?_⟩, ?_⟩
  · simp [smul_smul]
  · rintro ⟨y,hy,rfl⟩
    simpa [smul_smul] using W.neg_mem hy

variable [FiniteDimensional ℂ E]

theorem complexPart_finrank_lower (W : Submodule ℝ E) :
    finrank ℝ W - finrank ℂ E ≤ finrank ℂ (complexPart W) := by
  let J := (LinearEquiv.smulOfNeZero ℂ E I I_ne_zero).restrictScalars ℝ
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W (W.map J.toLinearMap)
  have hb := (W ⊔ W.map J.toLinearMap).finrank_le
  rw [← complexPart_eq_inf, J.finrank_map_eq] at hd
  have hr : finrank ℝ ((complexPart W).restrictScalars ℝ) = 2 * finrank ℂ (complexPart W) :=
    finrank_real_of_complex (complexPart W)
  rw [finrank_real_of_complex] at hb
  omega

omit [FiniteDimensional ℂ E] in
theorem exists_complex_plane (W : Submodule ℝ E) {a : ℕ}
    (ha : a ≤ finrank ℂ (complexPart W)) :
    ∃ U : Submodule ℂ E, U.restrictScalars ℝ ≤ W ∧ finrank ℂ U = a := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank ha
  let V := Submodule.span ℂ (Set.range v)
  refine ⟨V.map (complexPart W).subtype, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact complexPart_le W x.property
  · rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hv, Fintype.card_fin]

theorem exists_adapted_subspaces (W : Submodule ℝ E) :
    ∃ (U : Submodule ℂ E) (R : Submodule ℝ E),
      U.restrictScalars ℝ ⊔ R = W ∧ Disjoint (U.restrictScalars ℝ) R ∧
      finrank ℂ U = finrank ℝ W - finrank ℂ E ∧
      finrank ℝ R = finrank ℝ W - 2 * (finrank ℝ W - finrank ℂ E) := by
  obtain ⟨U,hU,hd⟩ := exists_complex_plane W (complexPart_finrank_lower W)
  obtain ⟨R,hr,hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq hU
  refine ⟨U,R,hs,hr,hd,?_⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq (U.restrictScalars ℝ) R
  rw [hs, hr.eq_bot, finrank_bot] at he
  have hu : finrank ℝ (U.restrictScalars ℝ) = 2 * finrank ℂ U := finrank_real_of_complex U
  omega

end Linear

/-- Euclidean product with the real metric of the sum of squares. -/
abbrev SplitSpace (a b : ℕ) :=
  WithLp 2 (EuclideanSpace ℂ (Fin a) × EuclideanSpace ℝ (Fin b))

section Hermitian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- An isometry with complex-linear restriction to the first factor. -/
theorem exists_adapted_isometry (W : Submodule ℝ E) {a b : ℕ}
    (ha : a ≤ finrank ℂ (complexPart W)) (hb : 2*a + b = finrank ℝ W) :
    ∃ T : SplitSpace a b ≃ₗᵢ[ℝ] W, ∀ c : ℂ, ∀ z : EuclideanSpace ℂ (Fin a),
      (T (WithLp.toLp 2 (c • z, 0)) : E) = c • (T (WithLp.toLp 2 (z, 0)) : E) := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨U,hU,hd⟩ := exists_complex_plane W ha
  let K := U.restrictScalars ℝ
  let R : Submodule ℝ E := Kᗮ ⊓ W
  have hk : finrank ℝ K = 2 * finrank ℂ U := finrank_real_of_complex U
  have hr : finrank ℝ R = b :=
    Submodule.finrank_add_inf_finrank_orthogonal' hU (by rw [hk, hd, hb])
  let A : EuclideanSpace ℂ (Fin a) ≃ₗᵢ[ℂ] U :=
    ((stdOrthonormalBasis ℂ U).reindex (finCongr hd)).repr.symm
  let B : EuclideanSpace ℝ (Fin b) ≃ₗᵢ[ℝ] R :=
    ((stdOrthonormalBasis ℝ R).reindex (finCongr hr)).repr.symm
  let F : SplitSpace a b →ₗ[ℝ] E :=
    LinearMap.comp
      (LinearMap.coprod ((U.subtype.comp A.toLinearEquiv.toLinearMap).restrictScalars ℝ)
        (R.subtype.comp B.toLinearEquiv.toLinearMap))
      (WithLp.linearEquiv 2 ℝ _).toLinearMap
  have hm (x : SplitSpace a b) : F x ∈ W :=
    W.add_mem (hU (A x.fst).property) (B x.snd).property.2
  have hn (x : SplitSpace a b) : ‖F x‖ = ‖x‖ := by
    change ‖(A x.fst : E) + (B x.snd : E)‖ = ‖x‖
    have ho : ⟪(A x.fst : E), (B x.snd : E)⟫_ℝ = 0 :=
      (K.mem_orthogonal _).mp (B x.snd).property.1 _ (A x.fst).property
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, ho, mul_zero,
      add_zero, WithLp.prod_norm_sq_eq_of_L2]
    change ‖A x.fst‖ ^ 2 + ‖B x.snd‖ ^ 2 = _
    rw [A.norm_map, B.norm_map]
  let G : SplitSpace a b →ₗᵢ[ℝ] W := { F.codRestrict W hm with norm_map' := hn }
  have hs : Function.Surjective G := by
    intro w
    have hw : (w : E) ∈ K ⊔ R := by
      rw [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hU]
      exact w.property
    obtain ⟨u,hu,r,hr',he⟩ := Submodule.mem_sup.mp hw
    obtain ⟨z,hz⟩ := A.surjective ⟨u,hu⟩
    obtain ⟨x,hx⟩ := B.surjective ⟨r,hr'⟩
    refine ⟨WithLp.toLp 2 (z,x), Subtype.ext ?_⟩
    change (A z : E) + (B x : E) = w
    rw [hz,hx]
    exact he
  refine ⟨LinearIsometryEquiv.ofSurjective G hs, fun c z => ?_⟩
  change (A (c • z) : E) + (B 0 : E) = c • ((A z : E) + (B 0 : E))
  simp

/-- In the collapsed case `k < 2*n` at least one real direction remains.
For `k ≤ n` the first factor is zero. For `n ≤ k` the second factor has
dimension `2*n - k`. -/
theorem exists_collapsed_isometry (W : Submodule ℝ E) {n k : ℕ}
    (hn : finrank ℂ E = n) (hk : finrank ℝ W = k) (hcollapse : k < 2*n) (hpos : 0 < k) :
    0 < k - 2*(k-n) ∧ (k-n) + (k - 2*(k-n)) ≤ n ∧
    ∃ T : SplitSpace (k-n) (k - 2*(k-n)) ≃ₗᵢ[ℝ] W, ∀ c : ℂ,
      ∀ z : EuclideanSpace ℂ (Fin (k-n)),
      (T (WithLp.toLp 2 (c • z, 0)) : E) = c • (T (WithLp.toLp 2 (z, 0)) : E) := by
  refine ⟨by omega, by omega, exists_adapted_isometry W ?_ (by omega)⟩
  simpa only [hk, hn] using complexPart_finrank_lower W

end Hermitian

end KahlerRigidity.CheegerColding
