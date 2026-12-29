import CheegerColding.HalfSpace

/-!
# Coordinates for the Euclidean half-space seen from an interior point
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

open scoped NNReal

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (m+1))
local notation "V" => EuclideanSpace ℝ (Fin m)

def splitFirst (m : ℕ) : EuclideanSpace ℝ (Fin (m+1)) ≃L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin m) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (x 0,WithLp.toLp 2 fun j : Fin m => x j.succ)
    invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (fun i => p.2 i))
    left_inv := by
      intro x
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    right_inv := by
      rintro ⟨a,w⟩
      ext <;> simp
    map_add' := by intros; ext <;> rfl
    map_smul' := by intros; ext <;> rfl }

theorem first_dist_sq (x y : E) :
    dist x y ^ 2 = dist (x 0) (y 0) ^ 2 +
      dist ((splitFirst m x).2) ((splitFirst m y).2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,EuclideanSpace.dist_sq_eq]
  rfl

theorem axis_norm {x : E} (hx : (splitFirst m x).2 = 0) (hp : 0 ≤ (splitFirst m x).1) :
    ‖x‖ = x 0 := by
  have h := first_dist_sq x 0
  rw [hx,map_zero] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ x 0 from hp)]
  simpa using h

theorem first_le_norm (x : E) : x 0 ≤ ‖x‖ :=
  (le_abs_self _).trans (PiLp.norm_apply_le x 0)

theorem first_le_dist (x y : E) : x 0 - y 0 ≤ dist x y :=
  (le_abs_self _).trans (by rw [← Real.dist_eq]; exact PiLp.dist_apply_le x y 0)

namespace HalfSpace

def embed (d : ℝ) (y : HalfSpace m) : E :=
  (splitFirst m).symm (d - y.snd, y.fst)

theorem first (d : ℝ) (y : HalfSpace m) : embed d y 0 = d - y.snd :=
  congrArg Prod.fst ((splitFirst m).apply_symm_apply (d - y.snd, y.fst))

theorem first_le (d : ℝ) (y : HalfSpace m) : embed d y 0 ≤ d := by
  rw [first]; exact sub_le_self _ y.snd.property

theorem isometry (d : ℝ) : Isometry (embed (m := m) d) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,first_dist_sq,first,first,prod_dist_sq,
    embed,embed,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  change dist (d - x.snd.val) (d - y.snd.val) ^ 2 + dist x.fst y.fst ^ 2 =
    dist x.fst y.fst ^ 2 + dist x.snd.val y.snd.val ^ 2
  rw [dist_sub_left,add_comm]

def sample (d : ℝ) (x : E) : HalfSpace m :=
  WithLp.toLp 2 ((splitFirst m x).2, (d - x 0).toNNReal)

theorem embed_sample {d : ℝ} {x : E} (h : ‖x‖ ≤ d) : embed d (sample d x) = x := by
  apply (splitFirst m).injective
  rw [embed,ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  change d - ((d - x 0).toNNReal : ℝ) = x 0
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr ((first_le_norm _).trans h)),sub_sub_cancel]

theorem embed_center {d : ℝ} (hd : 0 ≤ d) : embed (m := m) d (sample d 0) = 0 :=
  embed_sample (by simpa)

end HalfSpace
end CheegerColding