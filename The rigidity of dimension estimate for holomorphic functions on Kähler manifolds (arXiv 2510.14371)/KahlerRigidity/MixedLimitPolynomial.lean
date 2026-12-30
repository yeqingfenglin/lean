import KahlerRigidity.MixedLimit
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Explicit mixed polynomials

Restrict a polynomial on the real Euclidean plane to the real locus
of the complex factor and extend the resulting polynomial in those
coordinates. Agreement on every real line determines the entire
extension. Linear substitution preserves the total degree bound.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000
open Set Filter Metric MvPolynomial
open scoped Topology InnerProductSpace

namespace KahlerRigidity.CheegerColding.MixedLimit

variable {k n a b : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "Pₖ" => MvPolynomial (Fin k) ℂ
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ

local notation "V" => EuclideanSpace ℂ (Fin a)
local notation "R" => EuclideanSpace ℝ (Fin b)
local notation "Q" => MvPolynomial (Fin a ⊕ Fin b) ℂ

theorem degree_linear_substitution {σ τ : Type*} (f : σ → MvPolynomial τ ℂ)
    (h : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial σ ℂ) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [aeval_monomial,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,Finsupp.prod]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hs)
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (h i)).trans_eq (Nat.mul_one _))

def mixedEval (z : V) (y : R) : Q →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (fun i => z i) (fun j => (y j : ℂ)))

private def vectors (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (i : Fin k) : Q :=
  (∑ j : Fin a, X (Sum.inl j) * C ((T (axis a b ((EuclideanSpace.basisFun (Fin a) ℂ) j)))
    i : ℂ)) + (∑ j : Fin b, X (Sum.inr j) *
      C ((T (WithLp.toLp 2 (0,(EuclideanSpace.basisFun (Fin b) ℝ) j))) i : ℂ))

def mixedPolynomial (T : SplitSpace a b ≃ₗᵢ[ℝ] E) : Pₖ →ₐ[ℂ] Q :=
  aeval (vectors T)

theorem mixedPolynomial_degree (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (P : Pₖ) :
    (mixedPolynomial T P).totalDegree ≤ P.totalDegree := by
  apply degree_linear_substitution
  intro i
  unfold vectors
  apply (totalDegree_add _ _).trans
  apply max_le
  all_goals
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)

private def realVector (u : Fin a → ℝ) : V := WithLp.toLp 2 (fun j => (u j : ℂ))

private theorem mixed_real (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (P : Pₖ)
    (u : Fin a → ℝ) (y : R) :
    mixedEval (realVector u) y (mixedPolynomial T P) =
      realEval (T (WithLp.toLp 2 (realVector u,y))) P := by
  let v := (EuclideanSpace.basisFun (Fin a) ℂ)
  let w := (EuclideanSpace.basisFun (Fin b) ℝ)
  have hu : (∑ j, u j • v j) = realVector u := by
    have h : (∑ j, (u j : ℂ) • v j) = realVector u := v.sum_repr (realVector u)
    simpa only [Complex.coe_smul] using h
  have hy : (∑ j, y j • w j) = y := w.sum_repr y
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ V R).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ V R)
  have he : T (WithLp.toLp 2 (realVector u,y)) =
      ∑ j, u j • T (axis a b (v j)) + ∑ j, y j • T (L (w j)) := by
    simp_rw [← map_smul,← map_sum,hu,hy]
    rw [← map_add]
    change _ = T (WithLp.toLp 2 (realVector u,(0:R)) + WithLp.toLp 2 ((0:V),y))
    simp [← WithLp.toLp_add]
  let p := T (WithLp.toLp 2 (realVector u,y))
  have h : (mixedEval (realVector u) y).comp (mixedPolynomial T) =
      aeval (fun i => (p i : ℂ)) := by
    ext i
    simp only [AlgHom.comp_apply,mixedPolynomial,aeval_X,vectors,mixedEval,
      map_add,map_sum,map_mul,aeval_C,Sum.elim_inl,Sum.elim_inr]
    unfold p
    rw [he]
    have hsum {ι : Type} [Fintype ι] (w : ι → E) : (∑ j, w j) i = ∑ j, w j i :=
      map_sum (EuclideanSpace.proj i) w _
    simp only [PiLp.add_apply,hsum,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_sum,Complex.ofReal_mul]
    rfl
  exact DFunLike.congr_fun h P

private theorem line_identity {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hg : AnalyticOnNhd ℂ g univ) (h : ∀ t : ℝ, f t = g t) : f = g := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    have he : MapsTo (fun t : ℝ => (t : ℂ)) ({0}ᶜ) ({(0:ℂ)}ᶜ) := by
      intro x hx
      simpa using hx
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 0)).tendsto_nhdsWithin he
  apply hf.eq_of_frequently_eq hg (z₀ := 0)
  intro hne
  obtain ⟨t,ht'⟩ := (ht.eventually hne).exists
  exact ht' (h t)

/-- Equality on the real locus suffices because every complex point
lies on the complexification of one real affine line. -/
theorem EntireSlices.mixed_eval {T : SplitSpace a b ≃ₗᵢ[ℝ] E} {P : Pₖ}
    (h : EntireSlices T P) (z : V) (y : R) :
    mixedEval z y (mixedPolynomial T P) = realEval (T (WithLp.toLp 2 (z,y))) P := by
  let u (j) := (z j).re
  let v (j) := (z j).im
  let line (t : ℂ) : V := realVector u + t • realVector v
  have hline : Differentiable ℂ line := by unfold line; fun_prop
  have hl : line Complex.I = z := by
    ext j : 1
    change ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm,Complex.re_add_im]
  have hl' (t : ℝ) : line t = realVector (fun j => u j + t * v j) := by
    ext j : 1
    change (u j : ℂ) + t * (v j : ℂ) = ((u j + t * v j : ℝ) : ℂ)
    rw [Complex.ofReal_add,Complex.ofReal_mul]
  let f (t) := mixedEval (line t) y (mixedPolynomial T P)
  let g (t) := realEval (T (WithLp.toLp 2 (line t,y))) P
  have hf : AnalyticOnNhd ℂ f univ := by
    intro t _
    apply AnalyticAt.aeval_mvPolynomial
      (f := fun s => Sum.elim (fun j => line s j) (fun j => (y j : ℂ)))
    rintro (j|j)
    · exact ((EuclideanSpace.proj j).differentiable.comp hline).analyticAt _
    exact analyticAt_const
  have hg : AnalyticOnNhd ℂ g univ := fun t _ => ((h y).comp hline).analyticAt _
  have he : f = g := line_identity hf hg fun t => by
    unfold f g
    rw [hl']
    exact mixed_real T P _ y
  rw [← hl]
  exact congrFun he Complex.I

/-- The mixed-coordinate image of a space of real-coordinate polynomials. -/
def mixedImage (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (W : Submodule ℂ Pₖ) : Submodule ℂ Q :=
  LinearMap.range ((mixedPolynomial T).toLinearMap.comp W.subtype)

theorem finrank_mixedImage (T : SplitSpace a b ≃ₗᵢ[ℝ] E) (W : Submodule ℂ Pₖ)
    (h : ∀ P ∈ W, EntireSlices T P) :
    Module.finrank ℂ (mixedImage T W) = Module.finrank ℂ W := by
  let L := (mixedPolynomial T).toLinearMap.comp W.subtype
  have hi : Function.Injective L := by
    intro P P' he
    change mixedPolynomial T P.val = mixedPolynomial T P'.val at he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_realEval
    intro x
    obtain ⟨w,rfl⟩ := T.surjective x
    have hw : WithLp.toLp 2 (w.fst,w.snd) = w := rfl
    rw [map_sub,sub_eq_zero]
    have hz := congrArg (mixedEval w.fst w.snd) he
    rw [(h _ P.property).mixed_eval,(h _ P'.property).mixed_eval,hw] at hz
    exact hz
  exact (LinearEquiv.ofInjective L hi).finrank_eq.symm

end KahlerRigidity.CheegerColding.MixedLimit
