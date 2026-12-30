import KahlerRigidity.FiniteFibersAlternating
import KahlerRigidity.FiniteFibersPiola

/-!
# Complex derivatives of the Gram cofactors

The first-order operator in each frame direction obeys the ordinary
product rule. The holomorphic Hessian symmetries give a symmetric
derivative in the two row indices of the complex Gram matrix.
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

open scoped ComplexConjugate
open Equiv


def RowSmooth (f : X → ℂ) : Prop :=
  ContMDiff Iᵣ R ∞ (fun y => (f y).re) ∧ ContMDiff Iᵣ R ∞ (fun y => (f y).im)

def rowDifferential (f : X → ℂ) (x : X) (u : TX x) : ℂ :=
  ⟨mvfderiv Iᵣ (fun y => (f y).re) x u, mvfderiv Iᵣ (fun y => (f y).im) x u⟩

def rowDerivative (D : LeviCivitaData g) (F : X → Fin n → ℂ)
    (f : X → ℂ) (x : X) (i : Fin n) : ℂ :=
  rowDifferential f x (frame D F (Sum.inl i) x) -
    Complex.I * rowDifferential f x (frame D F (Sum.inr i) x)

variable {f h : X → ℂ}

omit [IsManifold (𝓡 m) ∞ X] in
theorem RowSmooth.mul (hf : RowSmooth (m := m) f) (hh : RowSmooth (m := m) h) :
    RowSmooth (m := m) (fun y => f y * h y) :=
  ⟨(hf.1.mul hh.1).sub (hf.2.mul hh.2),(hf.1.mul hh.2).add (hf.2.mul hh.1)⟩

omit [IsManifold (𝓡 m) ∞ X] in
theorem RowSmooth.const (c : ℂ) : RowSmooth (m := m) (fun _ : X => c) :=
  ⟨contMDiff_const,contMDiff_const⟩

omit [IsManifold (𝓡 m) ∞ X] in
theorem RowSmooth.prod {ι : Type*} (S : Finset ι) {u : ι → X → ℂ}
    (hu : ∀ i, RowSmooth (m := m) (u i)) :
    RowSmooth (m := m) (fun y => ∏ i ∈ S, u i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact RowSmooth.const _
  | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact (hu i).mul ih

omit [IsManifold (𝓡 m) ∞ X] in
theorem rowDifferential_mul (hf : RowSmooth (m := m) f) (hh : RowSmooth (m := m) h)
    (x : X) (v : TX x) :
    rowDifferential (fun y => f y * h y) x v =
      f x * rowDifferential h x v + h x * rowDifferential f x v := by
  have hd (a b : X → ℝ) (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b) :
      MDifferentiableAt Iᵣ R (fun y => a y * b y) x :=
    ((ha.mul hb) x).mdifferentiableAt (by simp)
  have h₁ := (hf.1 x).mdifferentiableAt (by simp)
  have h₂ := (hf.2 x).mdifferentiableAt (by simp)
  have h₃ := (hh.1 x).mdifferentiableAt (by simp)
  have h₄ := (hh.2 x).mdifferentiableAt (by simp)
  apply Complex.ext
  · simp only [rowDifferential,Complex.mul_re,Complex.add_re]
    rw [mvfderiv_fun_sub (hd _ _ hf.1 hh.1) (hd _ _ hf.2 hh.2),
      mvfderiv_fun_mul h₁ h₃,mvfderiv_fun_mul h₂ h₄]
    simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
    ring
  · simp only [rowDifferential,Complex.mul_im,Complex.add_im]
    rw [mvfderiv_fun_add (hd _ _ hf.1 hh.2) (hd _ _ hf.2 hh.1),
      mvfderiv_fun_mul h₁ h₄,mvfderiv_fun_mul h₂ h₃]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring

theorem rowDerivative_mul (D : LeviCivitaData g) (F : X → E)
    (hf : RowSmooth (m := m) f) (hh : RowSmooth (m := m) h) (x : X) (i : Fin n) :
    rowDerivative D F (fun y => f y * h y) x i =
      f x * rowDerivative D F h x i + h x * rowDerivative D F f x i := by
  unfold rowDerivative
  rw [rowDifferential_mul hf hh,rowDifferential_mul hf hh]
  ring

theorem rowDerivative_const (D : LeviCivitaData g) (F : X → E) (c : ℂ) (x : X) (i : Fin n) :
    rowDerivative D F (fun _ => c) x i = 0 := by
  simp [rowDerivative,rowDifferential,mvfderiv_const,show Complex.mk 0 0 = 0 from rfl]

theorem rowDerivative_prod (D : LeviCivitaData g) (F : X → E)
    {ι : Type*} [DecidableEq ι] (S : Finset ι) {u : ι → X → ℂ}
    (hu : ∀ i, RowSmooth (m := m) (u i)) (x : X) (i : Fin n) :
    rowDerivative D F (fun y => ∏ j ∈ S, u j y) x i =
      ∑ j ∈ S, (∏ k ∈ S.erase j, u k x) * rowDerivative D F (u j) x i := by
  induction S using Finset.induction_on with
  | empty => simp [rowDerivative_const]
  | @insert j S hj ih =>
    simp_rw [Finset.prod_insert hj]
    rw [rowDerivative_mul D F (hu j) (RowSmooth.prod S hu),ih,Finset.sum_insert hj,
      Finset.erase_insert hj,add_comm,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.erase_insert_of_ne (show j ≠ k from by rintro rfl; contradiction),
      Finset.prod_insert (fun h => hj (Finset.mem_of_mem_erase h)),mul_assoc]

def rowGram (D : LeviCivitaData g) (F : X → Fin n → ℂ) (x : X) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟨g.inner x (frame D F (Sum.inl j) x) (frame D F (Sum.inl i) x),
    g.inner x (frame D F (Sum.inr j) x) (frame D F (Sum.inl i) x)⟩

theorem rowGram_smooth (hf : HolomorphicTuple K F) (i j : Fin n) :
    RowSmooth (m := m) (fun y => rowGram D F y i j) :=
  ⟨fun x => (inner_reg g (frame_smooth K hf x _) (frame_smooth K hf x _)).self_of_nhds,
   fun x => (inner_reg g (frame_smooth K hf x _) (frame_smooth K hf x _)).self_of_nhds⟩


theorem frame_antilinear (hf : HolomorphicTuple K F) (i : Idx) (x : X) (v : TX x) :
    D.connection (frame D F i) x (K.J x v) =
      -K.J x (D.connection (frame D F i) x v) := by
  rw [← frame_anti K hf i x v,K.sq,neg_neg]

theorem frame_derivative_im (hf : HolomorphicTuple K F) (i : Fin n) (x : X) (v : TX x) :
    D.connection (frame D F (Sum.inr i)) x v =
      K.J x (D.connection (frame D F (Sum.inl i)) x v) := by
  rw [← frame_rotate K hf i]
  exact K.parallel _ _ (frame_smooth K hf x _).self_of_nhds v

theorem rowGram_derivative (hf : HolomorphicTuple K F) (i j k : Fin n) (x : X) :
    rowDerivative D F (fun y => rowGram D F y j k) x i =
      ⟨2 * g.inner x (D.connection (frame D F (Sum.inl k)) x
        (frame D F (Sum.inl i) x)) (frame D F (Sum.inl j) x),
       2 * g.inner x (D.connection (frame D F (Sum.inr k)) x
        (frame D F (Sum.inl i) x)) (frame D F (Sum.inl j) x)⟩ := by
  have he (l) : frame D F (Sum.inr l) x = K.J x (frame D F (Sum.inl l) x) :=
    (congrFun (frame_rotate K hf l) x).symm
  have hd (l l' : Idx) (v : TX x) := inner_derivative D (frame_smooth K hf x l)
    (frame_smooth K hf x l') v
  apply Complex.ext <;>
    simp only [rowDerivative,rowDifferential,rowGram,Complex.sub_re,Complex.sub_im,
      Complex.I_mul_re,Complex.I_mul_im,hd,he,frame_derivative_im K hf,
      frame_antilinear K hf,map_neg,_root_.neg_apply,K.sq,neg_neg,K.skew] <;> ring

theorem rowGram_symmetric (hf : HolomorphicTuple K F) (x : X) (i j k : Fin n) :
    rowDerivative D F (fun y => rowGram D F y j k) x i =
      rowDerivative D F (fun y => rowGram D F y i k) x j := by
  have h (a : Idx) (v w : TX x) :
      g.inner x (D.connection (frame D F a) x v) w =
        g.inner x (D.connection (frame D F a) x w) v := by
    unfold frame
    rw [← D.hessian_eq_inner_connection_gradient (parts_smooth K hf _ _),
      ← D.hessian_eq_inner_connection_gradient (parts_smooth K hf _ _),
      D.hessian_symm (parts_smooth K hf _)]
  rw [rowGram_derivative K hf,rowGram_derivative K hf,h (Sum.inl k) (frame D F (Sum.inl i) x),
    h (Sum.inr k) (frame D F (Sum.inl i) x)]

theorem signed_smooth (hf : HolomorphicTuple K F) (i : Fin n) (σ : Perm (Fin n)) :
    RowSmooth (m := m) (fun y => signedProduct (rowGram D F y) i σ) :=
  (RowSmooth.const _).mul (RowSmooth.prod _ (fun k => rowGram_smooth K hf (σ k) k))

theorem cofactor_cancellation (hf : HolomorphicTuple K F) (i : Fin n) (x : X) :
    ∑ σ : Perm (Fin n),
      rowDerivative D F (fun y => signedProduct (rowGram D F y) i σ) x (σ i) = 0 := by
  let H (a b c : Fin n) := rowDerivative D F (fun y => rowGram D F y b c) x a
  refine Eq.trans ?_ (signedDerivative_cancel (rowGram D F x) H (rowGram_symmetric K hf x) i)
  apply Finset.sum_congr rfl
  intro σ _
  let S := Finset.univ.erase i
  let v (k : Fin n) (y : X) := rowGram D F y (σ k) k
  have hv (k) : RowSmooth (m := m) (v k) := rowGram_smooth K hf _ _
  unfold signedProduct
  rw [rowDerivative_mul D F (RowSmooth.const _) (RowSmooth.prod S hv),
    rowDerivative_const,mul_zero,add_zero,rowDerivative_prod D F S hv]
  rfl


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
