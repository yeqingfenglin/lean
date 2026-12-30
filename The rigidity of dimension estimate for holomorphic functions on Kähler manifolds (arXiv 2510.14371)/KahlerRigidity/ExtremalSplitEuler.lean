import KahlerRigidity.ExtremalSplitJets

/-!
# Euler equations for the whole covariant jet

The derivative along the Euler field loses one degree with each spatial
derivative. All curvature terms have a transverse input and vanish.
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


variable {k : ℕ} {x : X} {T : CovariantTensorEvaluation m X k}

theorem tensor_normal (D : LeviCivitaData g) (hT : IsSmoothCovariantTensor T)
    (V : Fin k → ((y : X) → TX y)) (hV : ∀ i, SmoothField (V i) x)
    (h₀ : ∀ i a, D.connection (V i) x a = 0) (a : TX x) :
    D.covariantTensorDerivative T x (Fin.cons a (fun i => V i x)) =
      mvfderiv IR (fun y => T y (fun i => V i y)) x a := by
  have h := D.covariantTensorDerivative_on_fields hT V x
    (fun i => (hV i).self_of_nhds.mdifferentiableAt (by simp)) a
  obtain ⟨A,hA⟩ := hT.1 x
  simpa only [h₀,hA,A.map_update_zero,Finset.sum_const_zero,sub_zero] using h

theorem tensor_normal_tail (D : LeviCivitaData g)
    {U : CovariantTensorEvaluation m X (k+1)} (hU : IsSmoothCovariantTensor U)
    {W : TM} (hW : SmoothField W x)
    (V : Fin k → ((y : X) → TX y)) (hV : ∀ i, SmoothField (V i) x)
    (h₀ : ∀ i a, D.connection (V i) x a = 0) (a : TX x) :
    D.covariantTensorDerivative U x (Fin.cons a (Fin.cons (W x) (fun i => V i x))) =
      mvfderiv IR (fun y => U y (Fin.cons (W y) (fun i => V i y))) x a -
      U x (Fin.cons (D.connection W x a) (fun i => V i x)) := by
  let Z : Fin (k+1) → ((y : X) → TX y) := Fin.cons W V
  have hz (i) : SmoothField (Z i) x := by
    cases i using Fin.cases with
    | zero => simpa only [Z,Fin.cons_zero] using hW
    | succ i => simpa only [Z,Fin.cons_succ] using hV i
  have he (y : X) : (fun i => Z i y) = Fin.cons (W y) (fun i => V i y) := by
    funext i
    cases i using Fin.cases <;> simp [Z]
  have h := D.covariantTensorDerivative_on_fields hU Z x
    (fun i => (hz i).self_of_nhds.mdifferentiableAt (by simp)) a
  rw [Fin.sum_univ_succ] at h
  simp only [he] at h
  simp only [Z,Fin.cons_zero,Fin.cons_succ,h₀,Fin.update_cons_zero] at h
  obtain ⟨A,hA⟩ := hU.1 x
  simpa only [hA,A.map_update_zero,Finset.sum_const_zero,add_zero] using h

namespace Potential

variable (P : Potential D)

def Homogeneous (T : CovariantTensorEvaluation m X k) (d : ℝ) : Prop :=
  ∀ x (v : Fin k → TX x), D.covariantTensorDerivative T x (Fin.cons (P.W x) v) = d * T x v

theorem first_slot (hT : IsSmoothCovariantTensor T)
    (hs : P.Supported (D.covariantTensorDerivative T)) (a : TX x) (v : Fin k → TX x) :
    D.covariantTensorDerivative T x (Fin.cons (D.connection P.W x a) v) =
    D.covariantTensorDerivative T x (Fin.cons a v) := by
  obtain ⟨A,hA⟩ := (D.covariantTensorDerivative_isSmooth hT).1 x
  let w : Fin (k+1) → TX x := Fin.cons a v
  have h := hs x (Function.update w 0 (D.connection P.W x a - a)) 0 (by
    rw [Function.update_self]; exact P.cross_difference a)
  rw [hA,A.map_update_sub] at h
  simp only [w,Fin.update_cons_zero] at h
  rw [hA,hA]
  exact sub_eq_zero.mp h

theorem next_degree (hT : IsSmoothCovariantTensor T)
    (hs : P.Supported T) (hs' : P.Supported (D.covariantTensorDerivative T))
    {d : ℝ} (he : P.Homogeneous T d) :
    P.Homogeneous (D.covariantTensorDerivative T) (d-1) := by
  intro y v
  let a := v 0
  let w := Fin.tail v
  choose V hV hVs hV₀ _ using fun j => radial_unit D (w j)
  have hVw : (fun j => V j y) = w := funext hV
  have h₁ := tensor_normal D hT V hVs hV₀ a
  have h₂ := tensor_normal_tail D (D.covariantTensorDerivative_isSmooth hT)
    (P.regular y) V hVs hV₀ a
  have hh : (fun z => D.covariantTensorDerivative T z
      (Fin.cons (P.W z) (fun i => V i z))) =
      fun z => d * T z (fun i => V i z) := funext fun z => he z _
  rw [hh,mvfderiv_const_mul,←h₁,hVw,P.first_slot hT hs'] at h₂
  have hv : v = Fin.cons a w := (Fin.cons_self_tail v).symm
  rw [hv,P.swap_slots hT hs P.cross_radial,h₂]
  ring

theorem homogeneous_jet {u : X → ℝ} (hu : ContMDiff IR R ∞ u)
    (hn : ∀ x, P.Local (D.gradient u) x) {d : ℕ}
    (he : ∀ x, mvfderiv IR u x (P.W x) = d * u x) (k : ℕ) :
    P.Homogeneous (jet D u k) (d - (k:ℝ)) := by
  induction k with
  | zero =>
    intro y v
    simp only [jet,covariantTensorDerivative,Fin.cons_zero,Finset.univ_eq_empty,
      Finset.sum_empty,sub_zero,Nat.cast_zero]
    exact he y
  | succ k ih =>
    rw [Nat.cast_succ,←sub_sub]
    exact P.next_degree (jet_smooth D hu k) (P.supported_jet hu hn k)
      (P.supported_jet hu hn (k+1)) ih

end Potential

end KahlerRigidity.ExtremalSplit
