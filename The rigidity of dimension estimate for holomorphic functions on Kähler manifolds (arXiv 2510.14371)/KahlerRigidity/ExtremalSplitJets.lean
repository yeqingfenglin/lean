import KahlerRigidity.ExtremalSplitOrthogonal
import PoincareLib.Geometry.Riemannian.Tensor.Commutation.SecondDerivative
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.DerivativeRegularity

/-!
# Transverse inputs in the covariant jets of an extremal

A variation of a smooth transverse field is still transverse. The
curvature commutator allows the leading derivative slot to be exchanged
with the next one, without assuming that the jets are symmetric.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y


namespace Potential

variable (P : Potential D) {x : X} {k : ℕ}

def Cross (x : X) (w : TX x) : Prop :=
  ∃ V : TM, P.Transverse V x ∧ V x = w

theorem cross_difference (a : TX x) :
    P.Cross x (D.connection P.W x a - a) := by
  obtain ⟨A,rfl,hA,_⟩ := radial_unit D a
  refine ⟨fun y => D.connection P.W y (A y) - A y, ⟨?_,?_⟩,rfl⟩
  · filter_upwards [connection_reg D hA (P.regular x),hA] with y hy hz
    exact hy.sub_section hz
  · exact Eventually.of_forall fun y => P.difference_orth (A y)

theorem cross_derivative {S : TM} (hS : P.Transverse S x) (a : TX x) :
    P.Cross x (D.connection S x a) := by
  obtain ⟨A,rfl,hA,_⟩ := radial_unit D a
  exact ⟨_,P.transverse_derivative hS hA,rfl⟩

theorem cross_curvature {A : TM} (hA : SmoothField A x)
    (h : ∀ᶠ y in 𝓝 x, ∀ v w : TX y, P.Orth y (D.curvature y (A y) v w))
    (v w : TX x) : P.Cross x (D.curvature x (A x) v w) := by
  obtain ⟨V,rfl,hV,_⟩ := radial_unit D v
  obtain ⟨W,rfl,hW,_⟩ := radial_unit D w
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (hA.and (hV.and hW))
  have h₁ : VecSmooth s A := fun y hy =>
    (show ContMDiffAt IR ((IR).prod IR) ∞ (T% A) y from (hs hy).1).contMDiffWithinAt
  have h₂ : VecSmooth s V := fun y hy =>
    (show ContMDiffAt IR ((IR).prod IR) ∞ (T% V) y from (hs hy).2.1).contMDiffWithinAt
  have h₃ : VecSmooth s W := fun y hy =>
    (show ContMDiffAt IR ((IR).prod IR) ∞ (T% W) y from (hs hy).2.2).contMDiffWithinAt
  refine ⟨D.curvatureOnFields A V W, ⟨?_,?_⟩,
    D.curvatureOnFields_eq_curvature ho A V W h₁ h₂ h₃ hx⟩
  · filter_upwards [hA,hV,hW] with y ha hv hw
    exact D.contMDiffAt_curvatureOnFields ha hv hw
  · filter_upwards [ho.mem_nhds hx,h] with y hy h'
    rw [D.curvatureOnFields_eq_curvature ho A V W h₁ h₂ h₃ hy]
    exact h' _ _

theorem cross_radial (a b : TX x) : P.Cross x (D.curvature x (P.W x) a b) :=
  P.cross_curvature (P.regular x) (Eventually.of_forall fun _ => P.radial_image) a b

theorem cross_image {a : TX x} (ha : P.Cross x a) (b c : TX x) :
    P.Cross x (D.curvature x a b c) := by
  obtain ⟨A,hA,rfl⟩ := ha
  exact P.cross_curvature hA.1 (hA.2.mono fun _ hy => P.orthogonal_image hy) b c

def Supported (T : CovariantTensorEvaluation m X k) : Prop :=
  ∀ x (v : Fin k → TX x) i, P.Cross x (v i) → T x v = 0

theorem supported_tail {T : CovariantTensorEvaluation m X k} (hT : IsSmoothCovariantTensor T)
    (hs : P.Supported T) (v : Fin k → TX x) (i : Fin k)
    (hi : P.Cross x (v i)) (a : TX x) :
    D.covariantTensorDerivative T x (Fin.cons a v) = 0 := by
  choose U hu hU _ using fun j => radial_unit D (v j)
  obtain ⟨V,hV,hVi⟩ := hi
  let Z := Function.update U i V
  have hZ (j) : SmoothField (Z j) x := by
    by_cases hj : j = i
    · subst j
      rw [show Z i = V from Function.update_self ..]
      exact hV.1
    · rw [show Z j = U j from Function.update_of_ne hj ..]
      exact hU _
  have hx : (fun j => Z j x) = v := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [show Z i = V from Function.update_self ..]
      exact hVi
    · rw [show Z j = U j from Function.update_of_ne hj ..]
      exact hu j
  have hzero : (fun y => T y (fun j => Z j y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [P.transverse_near hV] with y hy
    exact hs y _ i ⟨V,hy,by rw [show Z i = V from Function.update_self ..]⟩
  have hsum (j : Fin k) : T x (Function.update v j (D.connection (Z j) x a)) = 0 := by
    apply hs x _ i
    by_cases hj : i = j
    · subst j
      rw [Function.update_self,show Z i = V from Function.update_self ..]
      exact P.cross_derivative hV a
    · rw [Function.update_of_ne hj]
      exact ⟨V,hV,hVi⟩
  have hd := D.covariantTensorDerivative_on_fields hT Z x
    (fun j => (hZ j).self_of_nhds.mdifferentiableAt (by simp)) a
  rw [hx,Poincare.mvfderiv_eq_of_eventuallyEq hzero,mvfderiv_const,zero_apply] at hd
  rw [hd,Finset.sum_eq_zero (fun i _ => hsum i),sub_zero]

theorem swap_slots {T : CovariantTensorEvaluation m X k} (hT : IsSmoothCovariantTensor T)
    (hs : P.Supported T) {a : TX x}
    (ha : ∀ b c, P.Cross x (D.curvature x a b c)) (b : TX x) (v : Fin k → TX x) :
    D.covariantTensorDerivative (D.covariantTensorDerivative T) x
        (Fin.cons a (Fin.cons b v)) =
      D.covariantTensorDerivative (D.covariantTensorDerivative T) x
        (Fin.cons b (Fin.cons a v)) := by
  rw [←sub_eq_zero,D.covariantTensorDerivative_commutator hT]
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ => hs x _ i ?_
  rw [Function.update_self]
  exact ha _ _

theorem supported_next {T : CovariantTensorEvaluation m X k} (hT : IsSmoothCovariantTensor T)
    (hs : P.Supported T) (ht : P.Supported (D.covariantTensorDerivative T)) :
    P.Supported (D.covariantTensorDerivative (D.covariantTensorDerivative T)) := by
  intro y v i
  have hd := D.covariantTensorDerivative_isSmooth hT
  rw [←Fin.cons_self_tail v]
  cases i using Fin.cases with
  | succ j =>
    rw [Fin.cons_succ]
    exact fun hj => P.supported_tail hd ht _ j hj _
  | zero =>
    rw [Fin.cons_zero,←Fin.cons_self_tail (Fin.tail v)]
    intro h
    rw [P.swap_slots hT hs (P.cross_image h)]
    apply P.supported_tail hd ht _ 0
    rwa [Fin.cons_zero]

end Potential

def jet (D : LeviCivitaData g) (u : X → ℝ) : (k : ℕ) → CovariantTensorEvaluation m X k
  | 0 => fun x _ => u x
  | k+1 => D.covariantTensorDerivative (jet D u k)

variable {u : X → ℝ}

theorem jet_smooth (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u) (k : ℕ) :
    IsSmoothCovariantTensor (jet D u k) := by
  induction k with
  | zero =>
    constructor
    · intro x
      let A : MultilinearMap ℝ (fun _ : Fin 0 => TangentSpace IR x) ℝ :=
        { toFun := fun _ => u x
          map_update_add' := by intro _ v i; exact Fin.elim0 i
          map_update_smul' := by intro _ v i; exact Fin.elim0 i }
      exact ⟨A,fun _ => rfl⟩
    · intro s _ V _
      exact hu.contMDiffOn
  | succ k ih => exact D.covariantTensorDerivative_isSmooth ih

theorem jet_one (D : LeviCivitaData g) (u : X → ℝ) (x : X) (v : Fin 1 → TX x) :
    jet D u 1 x v = mvfderiv IR u x (v 0) := by
  simp [jet,covariantTensorDerivative]

theorem Potential.supported_jet (P : Potential D) (hu : ContMDiff IR R ∞ u)
    (hn : ∀ x, P.Local (D.gradient u) x) (k : ℕ) :
    P.Supported (jet D u k) := by
  have h₀ : P.Supported (jet D u 0) := fun _ _ i => Fin.elim0 i
  have h₁ : P.Supported (jet D u 1) := by
    intro x v i hi
    have hi' : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨V,hV,he⟩ := hi
    rw [jet_one,←D.inner_gradient,←he,g.symm]
    exact hV.2.self_of_nhds _ (hn x)
  suffices h : ∀ j, P.Supported (jet D u j) ∧ P.Supported (jet D u (j+1)) from (h k).1
  intro j
  induction j with
  | zero => exact ⟨h₀,h₁⟩
  | succ j ih => exact ⟨ih.2,P.supported_next (jet_smooth D hu j) ih.1 ih.2⟩

end KahlerRigidity.ExtremalSplit
