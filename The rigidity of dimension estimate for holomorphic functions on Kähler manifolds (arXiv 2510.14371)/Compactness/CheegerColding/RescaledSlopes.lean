import CheegerColding.PoleRelation
import CheegerColding.ScaledVolume

/-!
# Rescaling the exceptional set and its volume
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

universe u
variable {X : Type u} [MetricSpace X] {Z : Type*} [MetricSpace Z]
  {ρ R r ε c : ℝ} {e : X ≃ Z} {o a b d : X}

theorem preimage_scaled_ball (hρ : 0 < ρ) (he : ∀ x y, dist (e x) (e y) = dist x y / ρ) :
    e ⁻¹' ball (e o) R = ball o (R*ρ) := by
  ext x
  rw [mem_preimage,mem_ball,mem_ball,he,div_lt_iff₀ hρ]

theorem preimage_scaled_slopeBad (hρ : 0 < ρ)
    (he : ∀ x y, dist (e x) (e y) = dist x y / ρ) :
    e ⁻¹' slopeBad (e o) R r ε 0 (poleRelation (e a) (e b) (e d) c) =
      slopeBad o (R*ρ) (r*ρ) ε 0 (poleRelation a b d c) := by
  have h (x : X) : poleRelation (e a) (e b) (e d) c (e x) =
      poleRelation a b d c x / ρ := by
    simp only [poleRelation,he]
    ring
  ext x
  simp only [mem_preimage,slopeBad,mem_ofPred_eq,mem_ball,he,div_lt_iff₀ hρ]
  refine and_congr_right fun _ => ?_
  rw [e.surjective.exists]
  apply exists_congr
  intro y
  rw [he,div_lt_iff₀ hρ,h,h,← sub_div,abs_div,abs_of_pos hρ,add_zero,add_zero,← mul_div_assoc,
    div_lt_div_iff_of_pos_right hρ]

variable [MeasurableSpace X] [BorelSpace X] {m : ℕ} {k : ℝ}

theorem RicciModel.exists_set_rescaling (M : RicciModel m k X) (r : Ioi (0:ℝ)) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
        (N : RicciModel m (k*r.val) Z) (e : X ≃ Z),
      (∀ x y, dist (e x) (e y) = dist x y / r.val) ∧
      ∀ S : Set Z, N.volume S = ENNReal.ofReal (r.val⁻¹)^(m+1) * M.volume (e ⁻¹' S) := by
  refine ⟨X,M.scaledSpace r,inferInstance,(inferInstance : BorelSpace X),M.rescale r,
    Equiv.refl X,M.scaled_dist r,?_⟩
  intro S
  rw [M.rescale_volume r,Measure.smul_apply,smul_eq_mul]
  rfl

end CheegerColding
