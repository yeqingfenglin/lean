import KahlerRigidity.ExtremalSplitNegative
import PoincareLib.Geometry.Riemannian.Curvature.LocalSecondBianchi

/-!
# Curvature insertion in the first slot of a parallel tensor

The inserted tensor is smooth and multilinear without any symmetry
assumption on the other slots.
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


variable {k : ℕ} {x : X}

theorem curv_swap (D : LeviCivitaData g) (x : X) (a b c : TX x) :
    D.curvature x a b c = -D.curvature x b a c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_neg]
  exact D.curvatureTensor_swap_first x a b v c

theorem curv_add_first (D : LeviCivitaData g) (x : X) (p a b c : TX x) :
    D.curvature x (p + a) b c = D.curvature x p b c + D.curvature x a b c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_add,add_apply]
  exact D.curvatureTensor_add_first x p a b v c

theorem curv_smul_first (D : LeviCivitaData g) (x : X) (t : ℝ) (a b c : TX x) :
    D.curvature x (t • a) b c = t • D.curvature x a b c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_smul,smul_apply,smul_eq_mul]
  exact D.curvatureTensor_smul_first x t a b v c

theorem curv_add_second (D : LeviCivitaData g) (x : X) (p a b c : TX x) :
    D.curvature x a (p + b) c = D.curvature x a p c + D.curvature x a b c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_add,add_apply]
  exact D.curvatureTensor_add_second x a p b v c

theorem curv_smul_second (D : LeviCivitaData g) (x : X) (t : ℝ) (a b c : TX x) :
    D.curvature x a (t • b) c = t • D.curvature x a b c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_smul,smul_apply,smul_eq_mul]
  exact D.curvatureTensor_smul_second x t a b v c

theorem curv_add_last (D : LeviCivitaData g) (x : X) (p a b c : TX x) :
    D.curvature x a b (p + c) = D.curvature x a b p + D.curvature x a b c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_add,add_apply]
  exact D.curvatureTensor_add_last x a b v p c

theorem curv_smul_last (D : LeviCivitaData g) (x : X) (t : ℝ) (a b c : TX x) :
    D.curvature x a b (t • c) = t • D.curvature x a b c := by
  apply (g.inner_isInvertible x).injective
  ext v
  rw [map_smul,smul_apply,smul_eq_mul]
  exact D.curvatureTensor_smul_last x t a b v c

theorem curv_zero_first (D : LeviCivitaData g) (x : X) (b c : TX x) :
    D.curvature x 0 b c = 0 := by
  simpa using curv_smul_first D x 0 (0 : TX x) b c

theorem curv_zero_second (D : LeviCivitaData g) (x : X) (a c : TX x) :
    D.curvature x a 0 c = 0 := by
  rw [curv_swap,curv_zero_first,neg_zero]

theorem curv_zero_last (D : LeviCivitaData g) (x : X) (a b : TX x) :
    D.curvature x a b 0 = 0 := by
  simpa using curv_smul_last D x 0 a b (0 : TX x)

theorem curv_sub_first (D : LeviCivitaData g) (x : X) (a p b c : TX x) :
    D.curvature x (a-p) b c = D.curvature x a b c - D.curvature x p b c := by
  rw [eq_sub_iff_add_eq,←curv_add_first,sub_add_cancel]

theorem curv_fields (D : LeviCivitaData g) {A B C : TM}
    (ha : SmoothField A x) (hb : SmoothField B x) (hc : SmoothField C x) :
    D.curvatureOnFields A B C x = D.curvature x (A x) (B x) (C x) := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (ha.and (hb.and hc))
  have h₁ : VecSmooth s A := fun y hy =>
    (show ContMDiffAt IR ((IR).prod IR) ∞ (T% A) y from (hs hy).1).contMDiffWithinAt
  have h₂ : VecSmooth s B := fun y hy =>
    (show ContMDiffAt IR ((IR).prod IR) ∞ (T% B) y from (hs hy).2.1).contMDiffWithinAt
  have h₃ : VecSmooth s C := fun y hy =>
    (show ContMDiffAt IR ((IR).prod IR) ∞ (T% C) y from (hs hy).2.2).contMDiffWithinAt
  exact D.curvatureOnFields_eq_curvature ho A B C h₁ h₂ h₃ hx

theorem curv_reg (D : LeviCivitaData g) {A B C : TM}
    (ha : SmoothField A x) (hb : SmoothField B x) (hc : SmoothField C x) :
    SmoothField (D.curvatureOnFields A B C) x := by
  filter_upwards [ha,hb,hc] with y hy hy' hz
  exact D.contMDiffAt_curvatureOnFields hy hy' hz

def curvatureSlot (D : LeviCivitaData g) (T : CovariantTensorEvaluation m X (k+1)) :
    CovariantTensorEvaluation m X (k+3) :=
  fun x v => T x (Fin.cons (D.curvature x (v 0) (v 1) (v 2))
    (Fin.tail (Fin.tail (Fin.tail v))))

theorem curvatureSlot_cons (D : LeviCivitaData g) (T : CovariantTensorEvaluation m X (k+1))
    (x : X) (a b c : TX x) (v : Fin k → TX x) :
    curvatureSlot D T x (Fin.cons a (Fin.cons b (Fin.cons c v))) =
    T x (Fin.cons (D.curvature x a b c) v) := by
  have h : (2 : Fin (k+3)) = (0 : Fin (k+1)).succ.succ := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt (show 2 < k+3 by omega)]
  unfold curvatureSlot
  rw [h]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail_cons]
  simp

variable {T : CovariantTensorEvaluation m X (k+1)}

def firstLinear (hT : IsSmoothCovariantTensor T) (x : X) (v : Fin k → TX x) :
    TX x →ₗ[ℝ] ℝ where
  toFun := fun a => T x (Fin.cons a v)
  map_add' := by
    intro a b
    obtain ⟨A,hA⟩ := hT.1 x
    simpa only [Fin.update_cons_zero,hA] using A.map_update_add (Fin.cons a v) 0 a b
  map_smul' := by
    intro t a
    obtain ⟨A,hA⟩ := hT.1 x
    simpa only [Fin.update_cons_zero,hA,RingHom.id_apply] using
      A.map_update_smul (Fin.cons a v) 0 t a

theorem curvatureSlot_smooth (D : LeviCivitaData g) (hT : IsSmoothCovariantTensor T) :
    IsSmoothCovariantTensor (curvatureSlot D T) := by
  constructor
  · intro y
    obtain ⟨A,hA⟩ := hT.1 y
    let d : DecidableEq (Fin (k+3)) := inferInstance
    refine ⟨{ toFun := curvatureSlot D T y
              map_update_add' := ?_
              map_update_smul' := ?_ },fun _ => rfl⟩
    · intro d' v i a b
      cases Subsingleton.elim d' d
      rw [←Fin.cons_self_tail v,←Fin.cons_self_tail (Fin.tail v),
        ←Fin.cons_self_tail (Fin.tail (Fin.tail v))]
      let z := Fin.tail (Fin.tail (Fin.tail v))
      have he (a : TX y) : T y (Fin.cons a z) = firstLinear hT y z a := rfl
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.update_cons_zero,curvatureSlot_cons,curv_add_first,
          show Fin.tail (Fin.tail (Fin.tail v)) = z from rfl,he,map_add]
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          simp only [←Fin.cons_update,Fin.update_cons_zero,curvatureSlot_cons,
            curv_add_second,show Fin.tail (Fin.tail (Fin.tail v)) = z from rfl,he,map_add]
        | succ i =>
          cases i using Fin.cases with
          | zero =>
            simp only [←Fin.cons_update,Fin.update_cons_zero,curvatureSlot_cons,
              curv_add_last,show Fin.tail (Fin.tail (Fin.tail v)) = z from rfl,he,map_add]
          | succ i =>
            simp only [←Fin.cons_update,curvatureSlot_cons]
            simp only [Fin.cons_update,hA,A.map_update_add]
    · intro d' v i t a
      cases Subsingleton.elim d' d
      rw [←Fin.cons_self_tail v,←Fin.cons_self_tail (Fin.tail v),
        ←Fin.cons_self_tail (Fin.tail (Fin.tail v))]
      let z := Fin.tail (Fin.tail (Fin.tail v))
      have he (a : TX y) : T y (Fin.cons a z) = firstLinear hT y z a := rfl
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.update_cons_zero,curvatureSlot_cons,curv_smul_first,
          show Fin.tail (Fin.tail (Fin.tail v)) = z from rfl,he,map_smul]
      | succ i =>
        cases i using Fin.cases with
        | zero =>
          simp only [←Fin.cons_update,Fin.update_cons_zero,curvatureSlot_cons,
            curv_smul_second,show Fin.tail (Fin.tail (Fin.tail v)) = z from rfl,he,map_smul]
        | succ i =>
          cases i using Fin.cases with
          | zero =>
            simp only [←Fin.cons_update,Fin.update_cons_zero,curvatureSlot_cons,
              curv_smul_last,show Fin.tail (Fin.tail (Fin.tail v)) = z from rfl,he,map_smul]
          | succ i =>
            simp only [←Fin.cons_update,curvatureSlot_cons]
            simp only [Fin.cons_update,hA,A.map_update_smul]
  · intro s hs V hV y hy
    have hv (i) : SmoothField (V i) y := by
      filter_upwards [hs.mem_nhds hy] with z hz
      exact (hV i z hz).contMDiffAt (hs.mem_nhds hz)
    let Z : Fin (k+1) → ((z : X) → TX z) :=
      Fin.cons (D.curvatureOnFields (V 0) (V 1) (V 2)) (Fin.tail (Fin.tail (Fin.tail V)))
    have hZ (i) : SmoothField (Z i) y := by
      cases i using Fin.cases with
      | zero => exact curv_reg D (hv 0) (hv 1) (hv 2)
      | succ i => exact hv i.succ.succ.succ
    apply ContMDiffAt.contMDiffWithinAt
    apply (hT.contMDiffAt_apply (X := Z) (fun i => (hZ i).self_of_nhds)).congr_of_eventuallyEq
    filter_upwards [(hv 0).eventually_nhds,(hv 1).eventually_nhds,
      (hv 2).eventually_nhds] with z hz₀ hz₁ hz₂
    unfold curvatureSlot
    rw [←curv_fields D hz₀ hz₁ hz₂]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

end KahlerRigidity.ExtremalSplit
