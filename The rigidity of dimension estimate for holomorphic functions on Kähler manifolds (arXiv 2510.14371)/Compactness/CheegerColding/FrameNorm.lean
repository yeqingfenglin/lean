import CheegerColding.DistanceRank
import CheegerColding.GramParseval
import CheegerColding.BiChart

/-!
# Control of the coordinate distortion on a regular tangent
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y T : Type*} [MetricSpace Y] [MetricSpace T] [ProperSpace T]
  {z a : Y} {v u : T} {U : Ultrafilter ℕ}
  {j : ℕ} {F : DistanceFrame j Y} {ε η : ℝ}

def DistanceFrame.coordinates (F : DistanceFrame j Y) (x : Y) : EuclideanSpace ℝ (Fin j) :=
  WithLp.toLp 2 fun i => dist x (F.axis i)

theorem DistanceFrame.continuous_coordinates (F : DistanceFrame j Y) :
    Continuous F.coordinates := by
  unfold coordinates
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => continuous_id.dist continuous_const))

omit [ProperSpace T] in
theorem DistanceFrame.distance_sq (F : DistanceFrame j Y) (A : TangentAt z v)
    (i : ℕ) (x : Rescaling Y (A.scale i)) :
    (dist (F.coordinates z) (F.coordinates x.val)/(A.scale i).val)^2 =
      ∑ a, A.poleHeight (F.axis a) i x ^ 2 := by
  rw [div_pow,EuclideanSpace.dist_sq_eq,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.dist_eq,sq_abs,TangentAt.poleHeight,div_pow]
  rfl

theorem DistanceFrame.Accurate.norm_limit (hF : F.Accurate ε z)
    (A : TangentAt z v) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : HasSegments Y) (ht : SplitsLines T)
    (e : EuclideanSpace ℝ (Fin j) ≃ᵢ T) (he : e 0 = v)
    (hε : 0 ≤ ε) (hsmall : (j:ℝ)*(j*(2*ε)) ≤ η) (hη : η ≤ 1/2)
    (x : ∀ i, Rescaling Y (A.scale i)) (hx : A.limit.Represents U x u) (hu : dist u v = 1) :
    ∃ b : ℝ, |b-1| ≤ 2*η ∧ Tendsto
      (fun i => (dist (F.coordinates z) (F.coordinates (x i).val)/(A.scale i).val)^2) U (𝓝 b) := by
  obtain ⟨d,hd,hpair,hlim⟩ := hF.directions A hU hs ht e.isometry he
    (fun _ _ _ => e.surjective _) hε
  let w := e.symm u
  have hw : ‖w‖ = 1 := by
    rw [← dist_zero_right w,← e.dist_eq,he,show e w = u from e.apply_symm_apply u,hu]
  have hx' : A.limit.Represents U x (e w) := by rwa [show e w = u from e.apply_symm_apply u]
  refine ⟨∑ a, inner ℝ (d a) w ^ 2,?_,?_⟩
  · cases j with
    | zero =>
      have hh : w = 0 := Subsingleton.elim _ _
      rw [hh,norm_zero] at hw
      exact (zero_ne_one hw).elim
    | succ j =>
      have hb := (frame_gram_error hpair).trans hsmall
      have hp := gram_parseval (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := j+1))
        (hb.trans hη) (fun a => (hd a).le) w
      simp only [hw,one_pow,mul_one] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  · simp_rw [F.distance_sq A]
    exact tendsto_finsetSum _ (fun a _ => (hlim a w x hx').pow 2)

end CheegerColding
