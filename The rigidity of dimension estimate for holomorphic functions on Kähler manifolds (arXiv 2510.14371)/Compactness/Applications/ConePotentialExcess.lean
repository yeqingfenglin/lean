import Applications.ConePotentialUniform
import PoincareLib.Geometry.Riemannian.ScalarOperators.Hessian.TraceBound
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition

/-!
# Subharmonic positive part of the excess in the radial gradient

The Bochner identity for a function whose Laplacian equals the real
dimension controls the excess of its squared gradient over twice its
value. A convex regularization gives strictly positive smooth tests.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))

variable {u : X → ℝ} {ε : ℝ}

def positivePart (ε t : ℝ) : ℝ := t + Real.sqrt (t^2 + ε^2)

theorem positivePart_smooth (hε : 0 < ε) : ContDiff ℝ ∞ (positivePart ε) :=
  contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun t => by change t^2 + ε^2 ≠ 0; positivity))

theorem positivePart_pos (hε : 0 < ε) (t : ℝ) : 0 < positivePart ε t := by
  have h : |t| < Real.sqrt (t^2 + ε^2) := by
    rw [Real.lt_sqrt (abs_nonneg _),sq_abs]
    exact lt_add_of_pos_right _ (by positivity)
  unfold positivePart
  linarith only [h,neg_le_abs t]

theorem le_positivePart (ε t : ℝ) : t ≤ positivePart ε t :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem positivePart_sq (ε t : ℝ) : (positivePart ε t)^2 ≤ 4*t^2 + 2*ε^2 := by
  unfold positivePart
  linarith only [Real.sq_sqrt (show 0 ≤ t^2 + ε^2 by positivity),
    sq_nonneg (t - Real.sqrt (t^2 + ε^2))]

private theorem sqrt_deriv (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (fun s => Real.sqrt (s^2 + ε^2)) (t / Real.sqrt (t^2 + ε^2)) t := by
  have h := (((hasDerivAt_id' t).pow 2).add_const (ε^2)).sqrt
    (by change t^2 + ε^2 ≠ 0; positivity)
  convert h using 1
  · rfl
  change t / Real.sqrt (t^2 + ε^2) =
    ((2:ℕ):ℝ) * t^(2-1) * 1 / (2 * Real.sqrt (t^2 + ε^2))
  norm_num
  ring

private theorem positivePart_deriv (hε : 0 < ε) :
    deriv (positivePart ε) = fun t => 1 + t / Real.sqrt (t^2 + ε^2) :=
  funext fun t => ((hasDerivAt_id' t).add (sqrt_deriv hε t)).deriv

private theorem deriv_nonneg (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (positivePart ε) t := by
  rw [positivePart_deriv hε]
  have hs : 0 < Real.sqrt (t^2 + ε^2) := by positivity
  have h := positivePart_pos hε t
  unfold positivePart at h
  field_simp
  linarith

private theorem deriv₂_nonneg (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (deriv (positivePart ε)) t := by
  have hs : 0 < Real.sqrt (t^2 + ε^2) := by positivity
  have h := (((hasDerivAt_id' t).div (sqrt_deriv hε t) hs.ne').const_add 1).deriv
  simp only [Pi.div_apply] at h
  rw [positivePart_deriv hε,h]
  apply div_nonneg _ (sq_nonneg _)
  field_simp
  linarith only [Real.sq_sqrt (show 0 ≤ t^2 + ε^2 by positivity),sq_nonneg ε]

def excess (D : LeviCivitaData g) (u : X → ℝ) (x : X) : ℝ :=
  energy D u x - 2*u x

variable (D : LeviCivitaData g)

theorem excess_smooth (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) :
    ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (excess D u) :=
  (smooth_energy D hu).sub (contMDiff_const.mul hu)

theorem excess_subharmonic (hb : ∀ y v, 0 ≤ D.ricci y v v)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) {x : X}
    (hΔ : D.laplacian u =ᶠ[𝓝 x] fun _ => (m:ℝ)+1) :
    0 ≤ D.laplacian (excess D u) x := by
  have he : D.laplacian u x = (m:ℝ)+1 := hΔ.self_of_nhds
  have ht := D.laplacian_sq_le_dim_mul_hessian_normSq u x
  rw [he,Nat.cast_add,Nat.cast_one,pow_two] at ht
  have h := le_of_mul_le_mul_left ht (by positivity : 0 < (m:ℝ)+1)
  unfold excess
  rw [D.laplacian_sub (h := fun y => 2*u y) (smooth_energy D hu) (contMDiff_const.mul hu),
    D.laplacian_const_mul,he]
  unfold energy
  rw [D.bochner_identity hu,Poincare.mvfderiv_eq_of_eventuallyEq hΔ,mvfderiv_const,zero_apply]
  linarith only [h,hb x (D.gradient u x)]

theorem positive_excess_subharmonic (hb : ∀ y v, 0 ≤ D.ricci y v v)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) {x : X}
    (hΔ : D.laplacian u =ᶠ[𝓝 x] fun _ => (m:ℝ)+1) (hε : 0 < ε) :
    0 ≤ D.laplacian (positivePart ε ∘ excess D u) x := by
  rw [D.laplacian_comp (excess_smooth D hu) (positivePart_smooth hε)]
  exact add_nonneg (mul_nonneg (deriv_nonneg hε _) (excess_subharmonic D hb hu hΔ))
    (mul_nonneg (deriv₂_nonneg hε _) (energy_nonneg D _ _))

end CheegerColding.ConePotential
