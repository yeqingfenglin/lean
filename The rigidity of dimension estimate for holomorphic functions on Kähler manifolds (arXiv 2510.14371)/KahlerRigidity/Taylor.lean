import KahlerRigidity.ThreeCircle
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Local analytic expansion and the Poincaré–Siegel map

We extract actual homogeneous coefficient polynomials from the analytic
expansion at a point. Only a local comparison in one direction between
coordinates and the distance is needed.
-/

noncomputable section
namespace KahlerRigidity
open MvPolynomial Filter
open scoped Topology

variable {σ : Type*} [Fintype σ] {Y : Type*} [MetricSpace Y]
  {A : Subalgebra ℂ (Y → ℂ)} {p : Y}

/-- A parametrization near p. The coordinate function is a local right
inverse, controlled by distance to p. The functions are analytic in these
coordinates. -/
structure AnalyticCoordinates (σ : Type*) [Fintype σ] (A : Subalgebra ℂ (Y → ℂ)) (p : Y) where
  param : (σ → ℂ) → Y
  center : param 0 = p
  coord : Y → σ → ℂ
  inverse : ∀ᶠ y in 𝓝 p, param (coord y) = y
  control : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 p, ‖coord y‖ ≤ K * dist p y
  analytic : ∀ f : A, AnalyticAt ℂ (f.val ∘ param) 0

private theorem homogeneous_diagonal {n : ℕ}
    (F : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) :
    ∃ P : MvPolynomial σ ℂ, IsHomogeneous P n ∧ ∀ z, eval z P = F (fun _ => z) := by
  classical
  let B := Pi.basisFun ℂ σ
  let term (u : Fin n → σ) : MvPolynomial σ ℂ :=
    (∏ i, X (u i)) * C (F (fun i => B (u i)))
  refine ⟨∑ u, term u, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro u _
    have hx : IsHomogeneous (∏ i, (X (u i) : MvPolynomial σ ℂ)) n := by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (u i)) (fun _ => 1)
        (fun i _ => isHomogeneous_X ℂ (u i))
    exact hx.mul (isHomogeneous_C σ _)
  · intro z
    have hz : (∑ j, z j • B j) = z := by simpa [B] using B.sum_repr z
    have he := F.toMultilinearMap.map_sum (α := fun _ => σ) (fun _ j => z j • B j)
    simp only [hz] at he
    rw [map_sum]
    refine Eq.trans ?_ he.symm
    apply Finset.sum_congr rfl
    intro u _
    rw [MultilinearMap.map_smul_univ]
    simp [term, smul_eq_mul]

namespace AnalyticCoordinates
variable (c : AnalyticCoordinates σ A p)

private def series (f : A) := (c.analytic f).choose

private theorem hasSeries (f : A) :
    HasFPowerSeriesAt (f.val ∘ c.param) (c.series f) 0 := (c.analytic f).choose_spec

private def piece (f : A) (j : ℕ) := (homogeneous_diagonal (c.series f j)).choose

theorem homogeneous (f : A) (j : ℕ) : IsHomogeneous (c.piece f j) j :=
  (homogeneous_diagonal (c.series f j)).choose_spec.1

private theorem eval_piece (f : A) (j : ℕ) (z : σ → ℂ) :
    eval z (c.piece f j) = c.series f j (fun _ => z) :=
  (homogeneous_diagonal (c.series f j)).choose_spec.2 z

private theorem piece_unique (f : A) {s : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hs : HasFPowerSeriesAt (f.val ∘ c.param) s 0) (j : ℕ) (z : σ → ℂ) :
    eval z (c.piece f j) = s j (fun _ => z) := by
  have h := (c.hasSeries f).sub hs
  rw [sub_self] at h
  rw [eval_piece]
  exact sub_eq_zero.mp (h.apply_eq_zero j z)

/-- The homogeneous Taylor polynomial of order j, linear in f. -/
def term (j : ℕ) : A →ₗ[ℂ] MvPolynomial σ ℂ where
  toFun f := c.piece f j
  map_add' f g := by
    apply MvPolynomial.funext
    intro z
    rw [map_add, c.eval_piece f, c.eval_piece g]
    exact c.piece_unique (f + g) ((c.hasSeries f).add (c.hasSeries g)) j z
  map_smul' a f := by
    apply MvPolynomial.funext
    intro z
    rw [smul_eval, c.eval_piece f]
    exact c.piece_unique (a • f) ((c.hasSeries f).const_smul (c := a)) j z

/-- The normalized Taylor coefficient of multi-index b. -/
def taylor (b : σ →₀ ℕ) : A →ₗ[ℂ] ℂ where
  toFun f := coeff b (c.term (weight b) f)
  map_add' f g := by rw [map_add, coeff_add]
  map_smul' a f := by rw [map_smul, coeff_smul]; rfl

theorem vanishing_bound {k : ℕ} (f : A)
    (hv : ∀ b, weight b < k → c.taylor b f = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 p, ‖f.val y‖ ≤ M * dist p y ^ k := by
  have hzero (j : ℕ) (hj : j < k) : c.piece f j = 0 := by
    ext b
    rw [coeff_zero]
    by_cases h : weight b = j
    · subst j
      exact hv b hj
    exact (c.homogeneous f j).coeff_eq_zero h
  have hs (z : σ → ℂ) : (c.series f).partialSum k z = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [← c.eval_piece, hzero j (Finset.mem_range.mp hj), map_zero]
  obtain ⟨M,hM,h⟩ := ((c.hasSeries f).isBigO_sub_partialSum_pow k).exists_nonneg
  obtain ⟨K,hK,hK'⟩ := c.control
  have ht : Tendsto c.coord (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm' hK'
    simpa using (((continuous_const (y := p)).dist continuous_id).tendsto p).const_mul K
  refine ⟨M * K ^ k, by positivity, ?_⟩
  filter_upwards [c.inverse, hK', ht.eventually h.bound] with y hi hy hz
  simp only [zero_add, hs, sub_zero, Function.comp_apply, hi, norm_pow, norm_norm] at hz
  refine hz.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy k) hM

/-- The multiplicity estimate (2.1), from annular comparison. -/
theorem orderBound (h : ThreeCircle p A) : OrderBound p c.taylor := by
  intro f hf t ht
  by_contra! hnone
  have hv (b : σ →₀ ℕ) (hb : weight b < ⌊t⌋₊ + 1) : c.taylor b f = 0 :=
    hnone b ((Nat.le_floor_iff ht.1).mp (by omega))
  have := h.order_le hf ht (c.vanishing_bound f hv)
  rw [Nat.cast_add, Nat.cast_one] at this
  exact (Nat.lt_floor_add_one t).not_ge this

/-- The Poincaré–Siegel map of degree d, in the monomial basis. -/
def jet (d : ℕ) : growthSpace A p d →ₗ[ℂ] ({b : σ →₀ ℕ // weight b ≤ d} → ℂ) where
  toFun f b := c.taylor b.val ⟨f.val, f.property.1⟩
  map_add' f g := by
    funext b
    exact (c.taylor b.val).map_add ⟨f.val, f.property.1⟩ ⟨g.val, g.property.1⟩
  map_smul' a f := by
    funext b
    exact (c.taylor b.val).map_smul a ⟨f.val, f.property.1⟩

theorem jet_injective (h : ThreeCircle p A) (d : ℕ) : Function.Injective (c.jet d) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hn
  let g : A := ⟨f.val, f.property.1⟩
  have hg : g ≠ 0 := fun e => hn (Subtype.ext (congrArg (fun a : A => a.val) e))
  obtain ⟨b,hb,he⟩ := c.orderBound h g hg d (HasGrowth.mem_exponents f.property.2)
  exact he (congrFun hf ⟨b, Nat.cast_le.mp hb⟩)

include c in
/-- The sharp dimension bound in Theorems 1.5 and 2.4. -/
theorem dimension_le (h : ThreeCircle p A) (d : ℕ) :
    Module.finrank ℂ (growthSpace A p d) ≤ N₁ (Fintype.card σ) d := by
  let : Finite {b : σ →₀ ℕ // weight b ≤ d} :=
    (Finsupp.finite_of_degree_le (σ := σ) d).to_subtype
  let := Fintype.ofFinite {b : σ →₀ ℕ // weight b ≤ d}
  have hh := LinearMap.finrank_le_finrank_of_injective (c.jet_injective h d)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, count_monomials] at hh
  exact hh

end AnalyticCoordinates
end KahlerRigidity
