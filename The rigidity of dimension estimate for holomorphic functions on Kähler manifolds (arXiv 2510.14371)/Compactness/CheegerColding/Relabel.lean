import CheegerColding.PointedDiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Changing the realization of a pointed limit

A bijective isometry transports the sampling maps. In particular a
rescaled Euclidean limit can always be represented with basepoint
zero and its usual norm.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {o : Y} {z : Z}

def PointedLimit.relabel (L : PointedLimit o X p) (e : Z ≃ᵢ Y) (he : e z = o) :
    PointedLimit z X p where
  sample i y := L.sample i (e y)
  base i := by rw [he,L.base]
  distortion R hR ε hε := by
    have hm {y : Z} (hy : y ∈ closedBall z R) : e y ∈ closedBall o R := by
      rw [mem_closedBall,← he,e.dist_eq]
      exact hy
    filter_upwards [L.distortion R hR ε hε] with i hi x hx y hy
    simpa only [e.dist_eq] using hi _ (hm hx) _ (hm hy)
  dense R hR ε hε := by
    filter_upwards [L.dense R hR ε hε] with i hi w hw
    obtain ⟨y,hy,hyw⟩ := hi w hw
    refine ⟨e.symm y,?_,by rwa [e.apply_symm_apply]⟩
    rw [mem_closedBall,← e.dist_eq,e.apply_symm_apply,he]
    exact hy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Rescaling.centeredEquiv (r : Ioi (0:ℝ)) (e : Y ≃ᵢ V) (o : Y) :
    V ≃ᵢ Rescaling Y r where
  toFun x := ⟨e.symm (r.val • x + e o)⟩
  invFun y := r.val⁻¹ • (e y.val - e o)
  left_inv x := by simp only [e.apply_symm_apply,add_sub_cancel_right,inv_smul_smul₀ (show 0 < r.val from r.property).ne']
  right_inv y := by
    cases y
    simp only [smul_inv_smul₀ (show 0 < r.val from r.property).ne',sub_add_cancel,e.symm_apply_apply]
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e.symm (r.val • x + e o)) (e.symm (r.val • y + e o)) / r.val = dist x y
    rw [e.symm.dist_eq,dist_add_right,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos r.property,mul_div_cancel_left₀ _ (show 0 < r.val from r.property).ne',dist_eq_norm]

@[simp] theorem Rescaling.centeredEquiv_zero (r : Ioi (0:ℝ)) (e : Y ≃ᵢ V) (o : Y) :
    centeredEquiv r e o 0 = ⟨o⟩ := by
  change (⟨e.symm (r.val • (0:V) + e o)⟩ : Rescaling Y r) = _
  simp

end CheegerColding
