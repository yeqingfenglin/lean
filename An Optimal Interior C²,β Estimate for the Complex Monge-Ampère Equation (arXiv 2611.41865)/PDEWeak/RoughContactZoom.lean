import PDEWeak.RoughContactMass
import PDEWeak.RoughLocal

/-!
# Rescaling the data for the contact argument

The potential is divided by the square of the scale. The equation then
pulls back with the original density floor, and the distributional lower
bound for the Laplacian of the root scales by the square of the radius.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Metric Set InteriorCMA InteriorCMA.Density
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} {p o : ComplexModel n} {u f : ComplexModel n → ℝ}
  {α K m L I a : ℝ}
local notation "X" => ComplexModel n

/-- All seven inputs of the contact estimate in an interior chart. -/
theorem zoom_data [NeZero n] (hu : Continuous u) (hs : BTSolution (interiorBall o) u f)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hflo : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (hi : (∫ z in ball o 2, root f z) ≤ I)
    (hm : 0 < m) (hL : 0 ≤ L) (ha : 0 < a) (hp : p ∈ ball o (2-2*a)) :
    Continuous (zoom p a u) ∧
      BTSolution (interiorBall 0) (zoom p a u) (pull p a f) ∧
      GradientBound (zoom p a u) (ball 0 2) α (a^(-(1-α))*K) ∧
      IntegrableOn (pull p a f) (ball 0 2) volume ∧
      (∀ᵐ z ∂volume.restrict (ball 0 2), m ≤ root (pull p a f) z) ∧
      Lower 0 (root (pull p a f)) (a^2*L) ∧
      (∫ z in ball (0:X) 2, root (pull p a f) z) ≤ (a⁻¹)^(2*n)*I := by
  have hmap : MapsTo (fun z => p + a • z) (ball (0:X) 2) (ball o 2) :=
    fun _ hz => chart_inside hp (zoom_mem p ha hz)
  obtain ⟨hf',hflo'⟩ := Rough.chart_data ha hmap hf hflo
  have data := (density_root_data hf hs.nonnegative hflo hL hl).1
  have hgn : ∀ᵐ z ∂volume.restrict (ball o 2), 0 ≤ root f z :=
    hflo.mono fun _ hz => hm.le.trans hz
  refine ⟨?_, hs.zoom ha hmap, grad.chart ha hp, hf', hflo',
    Rough.lower_chart ha hmap hl, mass_zoom ha hp data.int hgn hi⟩
  unfold zoom
  fun_prop

end PDEWeak.RoughContact
