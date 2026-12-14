import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Spectral estimates for the affine action in equation (6.2)

The basis element indexed by `none` represents constants. Projecting away
this coordinate intertwines the linear action with its nonconstant block.
Gershgorin's theorem then controls that block even when the constant terms
of the affine action are unbounded.
-/

noncomputable section
set_option autoImplicit false
open Filter Module
open scoped Topology

namespace LiuUniformization

variable {N : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The matrix on the quotient by the constant direction. Each column gives
the image of one basis function, so this is the transpose of the matrix
acting on a column of functions in (6.2). -/
def nonconstantBlock (L : Module.End ℂ U) (b : Basis (Option (Fin N)) ℂ U) :
    Matrix (Fin N) (Fin N) ℂ :=
  (LinearMap.toMatrix b b L).submatrix some some

/-- Each row disc lies in the open left half-plane. -/
def strictlyStableRows (B : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i, (B i i).re + (∑ j ∈ Finset.univ.erase i, ‖B i j‖) < 0

theorem strictlyStableRows.eigenvalue_neg {B : Matrix (Fin N) (Fin N) ℂ}
    (h : strictlyStableRows B) {μ : ℂ} (hμ : Module.End.HasEigenvalue B.toLin' μ) :
    μ.re < 0 := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [mem_closedBall_iff_norm] at hi
  have hle := (Complex.re_le_norm _).trans hi
  rw [Complex.sub_re] at hle
  exact lt_of_le_of_lt (by rw [add_comm]; exact sub_le_iff_le_add.mp hle) (h i)

/-- A strictly stable quotient forces the full generalized zero block into
the line of constants. No condition is imposed on the constant row. -/
theorem spectral_of_block (L : Module.End ℂ U) (e : U) (he : L e = 0)
    (b : Basis (Option (Fin N)) ℂ U) (hb : b none = e)
    (hrows : strictlyStableRows (nonconstantBlock L b)) :
    L.maxGenEigenspace 0 ≤ ℂ ∙ e ∧
      ∀ μ : ℂ, L.HasEigenvalue μ → μ ≠ 0 → μ.re < 0 := by
  let p (v : U) : Fin N → ℂ := fun i => b.repr v (some i)
  have hker (v : U) (h : p v = 0) : v ∈ ℂ ∙ e := by
    have hv (i : Fin N) : b.repr v (some i) = 0 := congrFun h i
    refine Submodule.mem_span_singleton.mpr ⟨b.repr v none, ?_⟩
    simpa only [Fintype.sum_option, hb, hv, zero_smul, Finset.sum_const_zero, add_zero]
      using b.sum_repr v
  have hinter (v : U) : (nonconstantBlock L b).toLin' (p v) = p (L v) := by
    funext i
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b L v) (some i)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_option] at h
    have hz : LinearMap.toMatrix b b L (some i) none = 0 := by
      rw [LinearMap.toMatrix_apply, hb, he, map_zero, Finsupp.zero_apply]
    rw [hz, zero_mul, zero_add] at h
    exact h
  have hneg (v : U) (μ : ℂ) (hne : p v ≠ 0)
      (hv : p (L v) = μ • p v) : μ.re < 0 :=
    hrows.eigenvalue_neg (Module.End.hasEigenvalue_of_hasEigenvector
      (x := p v) ⟨Module.End.mem_eigenspace_iff.mpr ((hinter v).trans hv), hne⟩)
  constructor
  · intro v hv
    rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hv
    obtain ⟨k, hk⟩ := hv
    apply hker
    induction k generalizing v with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hk
      funext i
      simp [p, hk]
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply] at hk
      by_contra hnv
      have h := hneg v 0 hnv (by rw [zero_smul]; exact ih hk)
      exact lt_irrefl (0 : ℝ) h
  · intro μ hμ hne
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine hneg v μ ?_ ?_
    · intro hp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker v hp)
      have hLv : L v = 0 := by rw [← hc, map_smul, he, smul_zero]
      exact smul_ne_zero hne hv.2 (hv.apply_eq_smul.symm.trans hLv)
    · funext i
      simp [p, hv.apply_eq_smul]

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {V : Submodule ℂ A}
  {T : Module.End ℂ A}

/-- The two spectral inputs for the invariant complement construction. -/
theorem spectral_of_rows (hV : ∀ x ∈ V, T x ∈ V)
    (e : V) (he : T e = 0) (b : Basis (Option (Fin N)) ℂ V) (hb : b none = e)
    (hrows : strictlyStableRows (nonconstantBlock (T.restrict hV) b)) :
    Module.End.maxGenEigenspace (T.restrict hV) 0 ≤ ℂ ∙ e ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (T.restrict hV) μ → μ ≠ 0 → μ.re < 0 :=
  spectral_of_block (T.restrict hV) e (Subtype.ext he) b hb hrows

variable {ι : Type*} {l : Filter ι} {d : Fin N → ℂ}

/-- Entrywise convergence to a strictly stable diagonal implies simultaneous
strict row estimates at all sufficiently large indices. -/
theorem eventually_strictlyStableRows {B : ι → Matrix (Fin N) (Fin N) ℂ}
    (hd : ∀ i, (d i).re < 0)
    (hlim : ∀ i j, Tendsto (fun k => B k i j) l (𝓝 (if i = j then d i else 0))) :
    ∀ᶠ k in l, strictlyStableRows (B k) := by
  unfold strictlyStableRows
  apply eventually_all.mpr
  intro i
  have hdiag : Tendsto (fun k => B k i i) l (𝓝 (d i)) := by simpa using hlim i i
  have hoff : Tendsto (fun k => ∑ j ∈ Finset.univ.erase i, ‖B k i j‖) l (𝓝 0) := by
    have h : ∀ j ∈ Finset.univ.erase i, Tendsto (fun k => ‖B k i j‖) l (𝓝 (0 : ℝ)) := by
      intro j hj
      simpa [(Finset.mem_erase.mp hj).1.symm] using (hlim i j).norm
    simpa using tendsto_finsetSum (a := fun _ => (0 : ℝ)) (Finset.univ.erase i) h
  exact ((Complex.continuous_re.continuousAt.tendsto.comp hdiag).add hoff).eventually_lt_const
    (by simpa using hd i)

/-- The operators and the bases may both vary along the blow-down sequence. -/
theorem eventually_spectral (T : ι → Module.End ℂ A)
    (hV : ∀ k, ∀ x ∈ V, T k x ∈ V) (e : V) (he : ∀ k, T k e = 0)
    (b : ι → Basis (Option (Fin N)) ℂ V) (hb : ∀ k, b k none = e)
    (hd : ∀ i, (d i).re < 0)
    (hlim : ∀ i j, Tendsto (fun k => nonconstantBlock ((T k).restrict (hV k)) (b k) i j)
      l (𝓝 (if i = j then d i else 0))) :
    ∀ᶠ k in l, Module.End.maxGenEigenspace ((T k).restrict (hV k)) 0 ≤ ℂ ∙ e ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue ((T k).restrict (hV k)) μ → μ ≠ 0 → μ.re < 0 := by
  filter_upwards [eventually_strictlyStableRows
    (B := fun k => nonconstantBlock ((T k).restrict (hV k)) (b k)) hd hlim] with k hk
  exact spectral_of_rows (hV k) e (he k) (b k) (hb k) hk

end LiuUniformization
