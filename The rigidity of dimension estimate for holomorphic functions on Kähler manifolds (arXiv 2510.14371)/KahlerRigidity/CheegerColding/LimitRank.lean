import KahlerRigidity.CheegerColding.RankBound
import KahlerRigidity.CheegerColding.Difference
import KahlerRigidity.Jets
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Full rank at a real point of a Euclidean limit

In twice the complex dimension, a family above the second dimension
threshold has a nonzero Jacobian minor of full complex size. Choose a
real point where that minor stays nonzero. Isotropy forces the complex
kernel to contain no nonzero real vector, so the selected functions
are local coordinates by the real inverse function theorem.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MvPolynomial
open scoped Matrix Topology

variable {n d : ℕ} {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ (Fin (2*n))
local notation "Poly" => MvPolynomial (Fin (2*n)) ℂ

/-- Find a square minor of the Jacobian which remains nonsingular after
evaluation on the real locus. -/
private theorem select_rows {P : ι → Poly}
    (hi : LinearIndependent ℂ P) (hd : ∀ i, (P i).totalDegree ≤ d)
    (ho : ∀ i j, ∑ a, pderiv a (P i) * pderiv a (P j) = 0)
    (hsize : N₃ n d + 1 ≤ Fintype.card ι) :
    ∃ (e : Fin n → ι) (x : E),
      (Matrix.of fun i j => realEval x (pderiv j (P (e i)))).rank = n := by
  classical
  obtain ⟨τ,t,u,hu,hr,hcard⟩ := isotropic_columns hi hd ho
  rw [Fintype.card_fin] at hr
  have ht : Fintype.card τ = n := by
    by_contra hne
    have hc : Fintype.card τ + d ≤ n - 1 + d := by omega
    have hb := hcard.trans (Nat.choose_le_choose d hc)
    unfold N₃ at hsize
    omega
  let K := FractionRing Poly
  let f := algebraMap Poly K
  let J : Matrix ι (Fin (2*n)) Poly := Matrix.of fun i j => pderiv j (P i)
  let c := u ∘ (Fintype.equivFinOfCardEq ht).symm
  let A : Matrix ι (Fin n) K := (J.map f).submatrix id c
  have hc : LinearIndependent K A.col :=
    hu.comp _ (Fintype.equivFinOfCardEq ht).symm.injective
  have ha : A.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card hc,Fintype.card_fin]
  obtain ⟨σ,g,hg,hspan,hli⟩ := exists_linearIndependent' K A.row
  let _ : Fintype σ := Fintype.ofInjective g hg
  have hs : Fintype.card σ = n := by
    rw [Matrix.rank_eq_finrank_span_row,← hspan,finrank_span_eq_card hli] at ha
    exact ha
  let e := g ∘ (Fintype.equivFinOfCardEq hs).symm
  let B := J.submatrix e c
  have hl : LinearIndependent K (f.mapMatrix B).row :=
    hli.comp _ (Fintype.equivFinOfCardEq hs).symm.injective
  have hn : B.det ≠ 0 := by
    have hd' := Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp hl)
    rw [← RingHom.map_det] at hd'
    exact fun h => hd' (by rw [h,map_zero])
  obtain ⟨x,hx⟩ : ∃ x : E, realEval x B.det ≠ 0 := by
    by_contra! h
    exact hn (eq_zero_of_realEval h)
  rw [AlgHom.map_det] at hx
  let U := Matrix.of fun i j => realEval x (pderiv j (P (e i)))
  refine ⟨e,x,le_antisymm (U.rank_le_card_height.trans (Fintype.card_fin _).le) ?_⟩
  have hm : ((realEval x).mapMatrix B).rank ≤ U.rank := Matrix.rank_submatrix_le U id c
  rwa [Matrix.rank_of_det_ne_zero hx,Fintype.card_fin] at hm

/-- A maximal isotropic row space is its own orthogonal complement.
The complex bilinear form restricts to a positive form on real vectors. -/
private theorem real_kernel {A : Matrix (Fin n) (Fin (2*n)) ℂ}
    (ha : A.rank = n) (ho : A * Aᵀ = 0) (v : E)
    (hv : A *ᵥ (fun j => (v j : ℂ)) = 0) : v = 0 := by
  have he : LinearMap.range Aᵀ.mulVecLin = LinearMap.ker A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul,ho]
      simp
    · have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
      change A.rank + _ = _ at h
      change Aᵀ.rank = _
      rw [Matrix.rank_transpose,ha]
      omega
  let w := fun j => (v j : ℂ)
  have hw : w ∈ LinearMap.range Aᵀ.mulVecLin := he.symm ▸ LinearMap.mem_ker.mpr hv
  obtain ⟨z,hz⟩ := hw
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hz
  have hzero : w ⬝ᵥ w = 0 := by
    calc
      _ = (z ᵥ* A) ⬝ᵥ w := by rw [hz]
      _ = 0 := by rw [← Matrix.dotProduct_mulVec,show A *ᵥ w = 0 from hv,dotProduct_zero]
  have ht : (fun j => v j) ⬝ᵥ (fun j => v j) = 0 := by
    apply Complex.ofReal_injective
    simpa only [dotProduct,w,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using hzero
  exact PiLp.ext fun i => congrFun (dotProduct_self_eq_zero.mp ht) i

variable {k : ℕ}

/-- Strict real derivative of the polynomial restricted to real vectors. -/
private theorem strict_derivative (P : MvPolynomial (Fin k) ℂ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∃ D : EuclideanSpace ℝ (Fin k) →L[ℝ] ℂ,
      HasStrictFDerivAt (fun z => realEval z P) D x ∧
      ∀ v, D v = ∑ j, realEval x (pderiv j P) * (v j : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_,?_⟩
    · simpa [realEval] using hasStrictFDerivAt_const (𝕜 := ℝ) a x
    · simp
  | add P Q hp hq =>
    obtain ⟨D,hD,hde⟩ := hp
    obtain ⟨L,hL,hle⟩ := hq
    refine ⟨D+L,?_,?_⟩
    · simpa only [map_add] using! hD.add hL
    · intro v
      simp only [add_apply,hde,hle,map_add,add_mul,Finset.sum_add_distrib]
  | mul_X P i hp =>
    obtain ⟨D,hD,hde⟩ := hp
    let L := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    have hL : HasStrictFDerivAt (fun z => realEval z (X i)) L x := by
      simpa only [realEval,aeval_X] using! L.hasStrictFDerivAt (x := x)
    refine ⟨realEval x P • L + realEval x (X i) • D,?_,?_⟩
    · simpa only [map_mul] using! hD.mul hL
    · intro v
      have hX : realEval x (X i) = (x i : ℂ) := aeval_X _ _
      simp only [add_apply,smul_apply,smul_eq_mul,hde,hX,pderiv_mul,map_add,map_mul,
        add_mul,Finset.sum_add_distrib,Finset.mul_sum]
      rw [Finset.sum_eq_single i (f := fun j => (realEval x P *
        realEval x (pderiv j (X i))) * (v j : ℂ))]
      · simp only [pderiv_X_self,map_one,mul_one,show L v = (v i : ℂ) from rfl]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      · intro j _ hj
        simp [pderiv_X_of_ne (Ne.symm hj)]
      · simp

/-- Above the second threshold a selection of the limiting polynomials
defines injective complex coordinates on a real closed ball. -/
theorem limit_rank {P : ι → Poly}
    (hi : LinearIndependent ℂ P) (hd : ∀ i, (P i).totalDegree ≤ d)
    (ho : ∀ i j, ∑ a, pderiv a (P i) * pderiv a (P j) = 0)
    (hsize : N₃ n d + 1 ≤ Fintype.card ι) :
    ∃ (e : Fin n → ι) (x : E) (R : ℝ), 0 < R ∧
      Set.InjOn (fun z i => realEval z (P (e i))) (Metric.closedBall x R) := by
  obtain ⟨e,x,hr⟩ := select_rows hi hd ho hsize
  let A := Matrix.of fun i j => realEval x (pderiv j (P (e i)))
  have hA : A * Aᵀ = 0 := by
    ext i j
    simpa only [A,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Matrix.zero_apply,
      map_sum,map_mul,map_zero] using congrArg (realEval x) (ho (e i) (e j))
  choose L hL hdL using fun i => strict_derivative (P (e i)) x
  let D : E →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.pi L
  have hiD : Function.Injective D.toLinearMap := by
    refine (injective_iff_map_eq_zero D.toLinearMap).mpr fun v hv => real_kernel hr hA v ?_
    funext i
    exact (hdL i v).symm.trans (congrFun hv i)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Fin n → ℂ) := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hiD
  let T := (LinearEquiv.ofBijective D.toLinearMap ⟨hiD,hb⟩).toContinuousLinearEquiv
  let F := fun (z : E) i => realEval z (P (e i))
  have hF : HasStrictFDerivAt F (T : E →L[ℝ] (Fin n → ℂ)) x := hasStrictFDerivAt_pi.mpr hL
  let U := hF.toOpenPartialHomeomorph F
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (U.open_source.mem_nhds hF.mem_toOpenPartialHomeomorph_source)
  exact ⟨e,x,R,hR,U.injOn.mono hsub⟩

end KahlerRigidity.CheegerColding
