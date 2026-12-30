import KahlerRigidity.FiniteFibersProjection
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Separating a union of affine sheets by the norm of a linear form

Multiplication by a fixed denominator gives a polynomial bound on all
the extra coordinates. We use this bound for a product over any union
of sheets, with the unselected sheets contributing the factor one.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open TopologicalSpace MvPolynomial
open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)


open private norm_of_squares from KahlerRigidity.FiniteCoordinatesProper
open scoped Classical
local notation "Y" => (Fin B.k → ℂ)
local notation "Z" => ((Fin n ⊕ Fin B.k) → ℂ)
local notation "Pₙ" => MvPolynomial (Fin n) ℂ


def scaleDenom : Pₙ := B.denominator (B.b+B.b)

theorem scaled_bound :
    ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : B.affine,
      ‖eval (B.affineProjection a) B.scaleDenom • a.val.2‖ ≤ C * (1 + ‖B.affineProjection a‖)^D := by
  choose P hP using fun i => B.affine_product i i
  let D := ∑ i, ∑ j, (P i j).totalDegree
  have hdeg (i j) : (P i j).totalDegree ≤ D := by
    refine (Finset.single_le_sum (s := Finset.univ) (f := fun j => (P i j).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, (P i j).totalDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hg (i j) : HasGrowth 0 D (fun z => eval z (P i j)) := growth_of_polynomial (hdeg i j)
  unfold HasGrowth at hg
  choose C hC h using hg
  refine ⟨D,∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,?_⟩
  intro a
  let z := B.affineProjection a
  let q := eval z B.scaleDenom
  let v := q • a.val.2
  have hv (i : Fin B.k) : v i * v i = ∑ j, eval z (P i j) * v j := by
    simp only [v,Pi.smul_apply,smul_eq_mul]
    calc
      _ = q * (q * (a.val.2 i * a.val.2 i)) := by ring
      _ = _ := by
        rw [show q * (a.val.2 i * a.val.2 i) = _ from hP i a,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [z]; ring
  refine (norm_of_squares v (fun i j => eval z (P i j)) hv).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by simpa [z] using h i j z

def basePart (u : Z) : E := fun i => u (Sum.inl i)
def extraPart (u : Z) : Y := fun i => u (Sum.inr i)

def affineFiber (z : E) : Finset B.affine :=
  if h : (B.affineProjection ⁻¹' {z}).Finite then h.toFinset else ∅

theorem mem_affineFiber {z : E} (h : (B.affineProjection ⁻¹' {z}).Finite) (a : B.affine) :
    a ∈ B.affineFiber z ↔ B.affineProjection a = z := by
  simp [affineFiber,h]

def traceFactor (T : Set B.affine) (L : Y →L[ℂ] ℂ) (u : Z) (a : B.affine) : ℂ :=
  if a ∈ T then L (eval (B.basePart u) B.scaleDenom • (B.extraPart u - a.val.2)) else 1

def traceProduct (T : Set B.affine) (L : Y →L[ℂ] ℂ) (u : Z) : ℂ :=
  ∏ a ∈ B.affineFiber (B.basePart u), B.traceFactor T L u a

theorem select_linear_form {a : B.affine} (T : Set B.affine) (ha : a ∉ T)
    (hfin : (B.affineProjection ⁻¹' {B.affineProjection a}).Finite)
    (hne : eval (B.affineProjection a) B.scaleDenom ≠ 0) :
    ∃ L : Y →L[ℂ] ℂ, B.traceProduct T L (Sum.elim a.val.1 a.val.2) ≠ 0 := by
  let S := (B.affineProjection ⁻¹' {B.affineProjection a}) ∩ T
  let _ : Finite S := (hfin.inter_of_left T).to_subtype
  let v (b : S) := eval (B.affineProjection a) B.scaleDenom • (a.val.2 - b.val.val.2)
  have hv (b : S) : v b ≠ 0 := by
    apply smul_ne_zero hne
    apply sub_ne_zero.mpr
    intro h
    have hb : a = b.val := Subtype.ext (Prod.ext (show B.affineProjection b.val = _ from b.property.1).symm h)
    exact ha (hb.symm ▸ b.property.2)
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) v hv
  refine ⟨L.toContinuousLinearMap,Finset.prod_ne_zero_iff.mpr ?_⟩
  intro b hb
  have hp := (B.mem_affineFiber hfin b).mp hb
  unfold traceFactor
  split_ifs with h
  · exact hL ⟨b,hp,h⟩
  · exact one_ne_zero

theorem traceProduct_zero (T : Set B.affine) (L : Y →L[ℂ] ℂ)
    {a : B.affine} (ha : a ∈ T) (hfin : (B.affineProjection ⁻¹' {B.affineProjection a}).Finite) :
    B.traceProduct T L (Sum.elim a.val.1 a.val.2) = 0 := by
  apply Finset.prod_eq_zero ((B.mem_affineFiber hfin a).mpr rfl)
  rw [traceFactor,if_pos ha,show B.extraPart (Sum.elim a.val.1 a.val.2) = a.val.2 from rfl,
    sub_self,smul_zero,map_zero]


theorem basePart_norm (u : Z) : ‖B.basePart u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm u (Sum.inl i)

theorem extraPart_norm (u : Z) : ‖B.extraPart u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm u (Sum.inr i)

theorem traceFactor_bound (T : Set B.affine) (L : Y →L[ℂ] ℂ) :
    ∃ (D : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (u : Z) (a : B.affine),
      B.affineProjection a = B.basePart u →
      ‖B.traceFactor T L u a‖ ≤ C * (1 + ‖u‖)^D := by
  obtain ⟨m,A,hA,h⟩ := B.scaled_bound
  let l := B.scaleDenom.totalDegree
  obtain ⟨M,hM,hq⟩ := growth_of_polynomial (le_refl l : B.scaleDenom.totalDegree ≤ l)
  refine ⟨m+l+1,1+‖L‖*(M+A),le_add_of_nonneg_right (by positivity),?_⟩
  intro u a ha
  let r := 1+‖u‖
  have hr : 1 ≤ r := le_add_of_nonneg_right (norm_nonneg _)
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hrz : 1+‖B.basePart u‖ ≤ r := add_le_add_right (B.basePart_norm u) _
  have h₁ : ‖eval (B.basePart u) B.scaleDenom • B.extraPart u‖ ≤ M * r^(m+l+1) := by
    rw [norm_smul]
    have hh := hq (B.basePart u)
    rw [dist_zero_left] at hh
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul (hh.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hrz _).trans (pow_le_pow_right₀ hr (by omega))) hM))
      ((B.extraPart_norm u).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) (by positivity)
  have h₂ : ‖eval (B.basePart u) B.scaleDenom • a.val.2‖ ≤ A * r^(m+l+1) := by
    have hh := h a
    rw [ha] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hrz _).trans (pow_le_pow_right₀ hr (by omega))) hA)
  unfold traceFactor
  split_ifs
  · rw [smul_sub]
    exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _)).trans
        (by
          rw [← add_mul,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)))
  · rw [norm_one]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hr)

theorem traceProduct_bound (T : Set B.affine) (L : Y →L[ℂ] ℂ) :
    ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ u : Z, eval (B.basePart u) B.divisor ≠ 0 →
      ‖B.traceProduct T L u‖ ≤ C * (1 + ‖u‖)^D := by
  obtain ⟨m,M,hM,h⟩ := B.traceFactor_bound T L
  refine ⟨m*B.k,M^B.k,by have : 0 < M := zero_lt_one.trans_le hM; positivity,?_⟩
  intro u hu
  have hf := B.affine_finite_fiber hu
  have hc : (B.affineFiber (B.basePart u)).card ≤ B.k := by
    rw [affineFiber,dif_pos hf.1,← Set.ncard_eq_toFinset_card _ hf.1]
    exact hf.2
  rw [traceProduct,norm_prod,pow_mul,← mul_pow]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun a ha =>
    h u a ((B.mem_affineFiber hf.1 _).mp ha))).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (by simp))) hc

end CheegerColding.GrowthFieldGenerators

end KahlerRigidity
