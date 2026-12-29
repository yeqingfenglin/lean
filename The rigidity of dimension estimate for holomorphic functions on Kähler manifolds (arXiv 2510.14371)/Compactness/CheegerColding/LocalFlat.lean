import CheegerColding.FullRank
import CheegerColding.HalfCoordinates

/-!
# Finite Euclidean balls in a nontrivial product

The transverse segment supplies one extra coordinate on a finite ball,
with no requirement that the segment extend to a line.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {k : ℕ}

def HasLocalFlat (k : ℕ) (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ R : ℝ, 0 < R → ∃ a : ℝ, 0 < a ∧ ∃ f : EuclideanSpace ℝ (Fin k) → Y,
    ∀ u ∈ closedBall 0 R, ∀ v ∈ closedBall 0 R, dist (f u) (f v) = dist u v * a

theorem localFlat_of_product (hs : HasSegments Y)
    (e : Y ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Z)) {a b : Z} (hab : a ≠ b) :
    HasLocalFlat (k+1) Y := by
  obtain ⟨γ,_,_,hγ⟩ := (hs.factor e 0).unit_speed a b
  let D := dist a b
  have hD : 0 < D := dist_pos.mpr hab
  let E := EuclideanSpace ℝ (Fin (k+1))
  let u (x : E) := WithLp.toLp 2 ((splitFirst k x).2,γ (x 0 + D/2))
  have ht (x : E) (hx : ‖x‖ ≤ D/2) : x 0 + D/2 ∈ Icc 0 D := by
    have hn : -x 0 ≤ ‖x‖ := (first_le_norm (-x)).trans_eq (norm_neg x)
    exact ⟨by linarith, by linarith [first_le_norm x]⟩
  have hi (x : E) (hx : ‖x‖ ≤ D/2) (y : E) (hy : ‖y‖ ≤ D/2) :
      dist (u x) (u y) = dist x y := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq,first_dist_sq]
    change _ + dist (γ (x 0 + D/2)) (γ (y 0 + D/2))^2 = _
    rw [hγ _ (ht _ hx) _ (ht _ hy),dist_add_right,add_comm]
    rfl
  intro R hR
  let t := D/2/R
  have hp : 0 < t := by unfold t; positivity
  have hmem (x : E) (hx : x ∈ closedBall 0 R) : ‖t • x‖ ≤ D/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hp.le).trans_eq
      (div_mul_cancel₀ _ hR.ne')
  refine ⟨t,hp,fun x => e.symm (u (t • x)),fun x hx y hy => ?_⟩
  rw [e.symm.dist_eq,hi _ (hmem _ hx) _ (hmem _ hy),dist_smul₀,Real.norm_eq_abs,abs_of_pos hp,mul_comm]

theorem SplitsEuclidean.of_no_localFlat (h : SplitsEuclidean k Y) (hs : HasSegments Y)
    (o : Y) (hn : ¬ HasLocalFlat (k+1) Y) :
    Nonempty (Y ≃ᵢ EuclideanSpace ℝ (Fin k)) := by
  obtain ⟨Z,d,⟨e⟩⟩ := h
  have hz (a b : Z) : a = b := by
    by_contra hab
    exact hn (localFlat_of_product hs e hab)
  have hi : Isometry (fun y => (e y).fst) := by
    apply Isometry.of_dist_eq
    intro x y
    have he := prod_dist_sq (e x) (e y)
    rw [e.dist_eq,hz (e x).snd (e y).snd,dist_self] at he
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
    simpa using he.symm
  have hsurj : Function.Surjective (fun y => (e y).fst) :=
    fun a => ⟨e.symm (WithLp.toLp 2 (a,(e o).snd)),by simp⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨hi.injective,hsurj⟩,hi⟩⟩

end CheegerColding