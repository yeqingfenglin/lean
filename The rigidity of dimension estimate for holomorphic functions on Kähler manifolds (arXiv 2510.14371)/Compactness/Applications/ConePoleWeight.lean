import Applications.ConePoleTesting
import Applications.ConePotentialBasic
import KahlerRigidity.ContactTrace

/-!
# Combining the radial potential with a shell pole
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

open UniformWeight RiemannianMetric

variable {q x : X} {R r s a c A B L C M ε : ℝ} {u χ φ : X → ℝ} {f : X → ℂ}


def weight (n : ℕ) (A R : ℝ) (u ℓ : X → ℝ) (y : X) :=
  A/R^2*u y + polePower n * ℓ y

variable {K} {ℓ : X → ℝ} {t : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
private theorem trace_scaled (K : ParallelComplexStructure D) (b : ℝ)
    (u : X → ℝ) (y : X) (w : T y) :
    K.planeTrace (fun z => b * u z) y w = b * K.planeTrace u y w := by
  rw [planeTrace,planeTrace,D.hessian_const_mul,D.hessian_const_mul,mul_add]

theorem weight_psh (hu : Sharp K q R (1/1000) u)
    (hR : 0 < R) (hc : 0 < c) (hs : c*R ≤ s) (hC : 0 < C)
    (hA : 0 < A) (hA' : polePower n * C / c^2 ≤ A)
    (hℓ : ContMDiff Iᵣ IR ∞ ℓ)
    (ht : ∀ y w, -C/s^2*g.inner y w w ≤ K.planeTrace ℓ y w) :
    ContMDiff Iᵣ IR ∞ (weight n A R u ℓ) ∧
      ∀ y ∈ ball q R, ∀ w, 0 ≤ K.planeTrace (weight n A R u ℓ) y w := by
  have ha : ContMDiff Iᵣ IR ∞ (fun z => A/R^2 * u z) := contMDiff_const.mul hu.smooth
  have hb : ContMDiff Iᵣ IR ∞ (fun z => polePower n * ℓ z) := contMDiff_const.mul hℓ
  refine ⟨ha.add hb,?_⟩
  intro y hy w
  unfold weight
  rw [K.planeTrace_add (Eventually.of_forall ha) (Eventually.of_forall hb),
    trace_scaled,trace_scaled]
  have hp := polePower_pos n
  have hn : 0 ≤ g.inner y w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (g.pos y w hw).le
  have hf := (le_mul_of_one_le_left hn (show (1:ℝ) ≤ 2 - 1/1000 by norm_num)).trans
    (hu.levi y hy w)
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ A/R^2))
    (mul_le_mul_of_nonneg_left (ht y w) hp.le))
  have h₁ : polePower n * C / s^2 ≤ A/R^2 := by
    refine (div_le_div_of_nonneg_left (mul_pos hp hC).le (by positivity : 0 < (c*R)^2)
      (pow_le_pow_left₀ (mul_pos hc hR).le hs 2)).trans ?_
    rw [mul_pow,← div_div]
    exact div_le_div_of_nonneg_right hA' (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right h₁ hn
  rw [neg_div,neg_mul,mul_neg,← mul_assoc (polePower n),← mul_div_assoc]
  exact sub_nonneg.mpr hh

theorem radial_upper (hu : Sharp K q R (1/1000) u)
    (hR : 0 < R) (hA : 0 < A) {y : X} (hy : y ∈ ball q R) :
    A/R^2 * u y ≤ A := by
  have h₁ : dist q y ≤ R := (dist_comm _ _).trans_le (mem_ball.mp hy).le
  have h₂ : u y ≤ R^2 := by
    linarith only [(abs_le.mp (hu.value y hy)).2,
      pow_le_pow_left₀ dist_nonneg h₁ 2,sq_nonneg R]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ A/R^2)).trans_eq
    (div_mul_cancel₀ _ (by positivity))

theorem weight_near_center (hu : Sharp K q R (1/1000) u)
    (hR : 0 < R) (hA : 0 < A) (hl : ∀ y, ℓ y ≤ 0)
    (y : X) (hy : y ∈ ball q ((1/100)*R)) :
    weight n A R u ℓ y ≤ 11*A/10000 := by
  have hy' : y ∈ ball q R := ball_subset_ball (by linarith) hy
  have h₁ : dist q y ≤ 1/100*R := (dist_comm _ _).trans_le (mem_ball.mp hy).le
  have h₂ : u y ≤ (11/10000)*R^2 := by
    linarith only [(abs_le.mp (hu.value y hy')).2,
      pow_le_pow_left₀ dist_nonneg h₁ 2,sq_nonneg R]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (polePower_pos n).le (hl y))).trans
      ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ A/R^2)).trans_eq (by field_simp))

theorem weight_transition (hu : Sharp K q R (1/1000) u)
    (hR : 0 < R) (hA : 0 < A) (hx : R/10 ≤ dist q x)
    (hs : s ≤ R/12) (hl : ∀ y, s/4 ≤ dist x y → ℓ y = 0)
    (y : X) (hy : y ∈ ball q R) (h₁ : s/4 ≤ dist x y) (h₂ : dist x y ≤ s/3) :
    14*A/10000 ≤ weight n A R u ℓ y := by
  have hd : 7/100 * R ≤ dist q y := by
    linarith only [hx,hs,h₂,hR,dist_triangle_right q x y]
  have h₃ : 14/10000 * R^2 ≤ u y := by
    linarith only [(abs_le.mp (hu.value y hy)).1,
      pow_le_pow_left₀ (by positivity) hd 2,sq_nonneg R]
  rw [weight,hl y h₁,mul_zero,add_zero]
  exact (show 14*A/10000 = A/R^2 * (14/10000*R^2) by field_simp).trans_le
    (mul_le_mul_of_nonneg_left h₃ (by positivity))

end ConePole

end CheegerColding.ConePotential
