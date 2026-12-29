import CheegerColding.Representatives
import CheegerColding.TangentExistence

/-!
# Sampling an arbitrary local obstruction at unit distance in a tangent
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {o z : Y} {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}

theorem PointedLimit.unit_obstruction (L : PointedLimit o X p)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    {P : Y → Prop} (h : ∀ r : ℝ, 0 < r → ∃ y : Y, y ≠ z ∧ dist z y < r ∧ P y)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (v u : T) (A : TangentAt z v)
      (x : ∀ i, Rescaling Y (A.scale i)), dist u v = 1 ∧ A.limit.Represents U x u ∧
        (∀ i, dist z (x i).val = (A.scale i).val) ∧ ∀ i, P (x i).val := by
  let R (i : ℕ) := 1 / ((i:ℝ)+1)
  have hp (i : ℕ) : 0 < R i := by unfold R; positivity
  choose y hy hy' hP using fun i => h (R i) (hp i)
  let r (i : ℕ) : Ioi (0:ℝ) := ⟨dist z (y i),dist_pos.mpr (hy i).symm⟩
  have hr (i : ℕ) : (r i).val ≤ 1 :=
    (hy' i).le.trans ((div_le_one (by positivity)).mpr (by simp))
  have hlim : Tendsto (fun i => (r i).val) atTop (𝓝 0) :=
    squeeze_zero (fun i => (r i).property.le) (fun i => (hy' i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,T,d,v,hφ,hT,A,hA⟩ := L.tangent_subsequence M hk z r hr hlim
  let _ := hT
  let x (i : ℕ) : Rescaling Y (A.scale i) := ⟨y (φ i)⟩
  have hx (i : ℕ) : dist z (x i).val = (A.scale i).val :=
    congrArg Subtype.val (congrFun hA i).symm
  have he (i : ℕ) : dist (x i) (⟨z⟩ : Rescaling Y (A.scale i)) = 1 := by
    change dist (x i).val z / (A.scale i).val = 1
    rw [dist_comm,hx,div_self (A.scale i).property.ne']
  obtain ⟨u,hu⟩ := A.limit.represents_bounded hU x zero_lt_one
    (Eventually.of_forall fun i => (he i).le)
  refine ⟨T,d,hT,v,u,A,x,?_,hu,hx,fun i => hP (φ i)⟩
  exact tendsto_nhds_unique (hu.dist_limit (A.limit.represents_base U) hU)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (he i).symm))

end CheegerColding
