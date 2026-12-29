import CheegerColding.GramBounds
import CheegerColding.HeightMean

/-!
# Harmonic frames with independent source and target dimensions
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric GradientEstimate
open scoped InnerProductSpace

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}
  {D : LeviCivitaData g} {j : ℕ} {x : X} {u : Fin j → X → ℝ} {L : ℝ}

def valueVector {X : Type*} (u : Fin j → X → ℝ) (x : X) (i : Fin j) := u i x

def gramField (D : LeviCivitaData g) (u : Fin j → X → ℝ) (x : X) : GramArray j :=
  fun i l => g.inner x (D.gradient (u i) x) (D.gradient (u l) x)

def frameHessian (D : LeviCivitaData g) (u : Fin j → X → ℝ) (x : X) :=
  ∑ i, hessianSq D (u i) x

theorem frameHessian_nonneg (D : LeviCivitaData g) (u : Fin j → X → ℝ) (x : X) :
    0 ≤ frameHessian D u x :=
  Finset.sum_nonneg fun _ _ => hessianSq_nonneg _ _ _

theorem gramField_smooth (D : LeviCivitaData g)
    (hu : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)) :
    ContMDiff (𝓡 (m+1)) 𝓘(ℝ,GramArray j) ∞ (gramField D u) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply contMDiff_pi_space.mpr
  intro i
  apply contMDiff_pi_space.mpr
  intro l x
  exact (D.contMDiffAt_gradient (hu i x)).inner_bundle (D.contMDiffAt_gradient (hu l x))

theorem gramField_bound (D : LeviCivitaData g) (hL : 0 ≤ L)
    (hl : ∀ i, g.tangentNorm x (D.gradient (u i) x) ≤ L) :
    ‖gramField D u x‖ ≤ L^2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro l
  rw [Real.norm_eq_abs,sq]
  exact (abs_real_inner_le_norm (D.gradient (u i) x) (D.gradient (u l) x)).trans
    (mul_le_mul (hl i) (hl l) (norm_nonneg _) hL)

theorem gramField_error (G : GramArray j) :
    ‖G - gramUnit j‖ ≤ ∑ b, ∑ a, |G a b - gramUnit j a b| := by
  let f (b a : Fin j) := |G a b - gramUnit j a b|
  have hn (b) : 0 ≤ ∑ a, f b a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun b _ => hn b)
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro b
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := f b) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ b))

variable [MeasurableSpace X] [BorelSpace X]

structure HarmonicCoordinates (D : LeviCivitaData g) (o : X) (L η : ℝ)
    (u : Fin j → X → ℝ) : Prop where
  smooth : ∀ i, ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (u i)
  compact : ∀ i, HasCompactSupport (u i)
  harmonic : ∀ i, ∀ y ∈ ball o 5, D.laplacian (u i) y = 0
  lip : ∀ i, ∀ y ∈ ball o 5, g.tangentNorm y (D.gradient (u i) y) ≤ L
  gram : MeanBound g.volumeMeasure (ball o 5) (fun y => ‖gramField D u y - gramUnit j‖) η
  hess : MeanBound g.volumeMeasure (ball o 5) (frameHessian D u) 1

end CheegerColding
