import KahlerRigidity.DivisionReplacement
import PoincareLib.Geometry.Riemannian.Measure.Green.CompactSupport

/-!
# Dirichlet energy bounds for the scalar mean value argument

A function with Laplacian at least one and bounded gradient provides
the required quantitative Dirichlet Poincaré constant. For a nonnegative
subharmonic function, integration by parts controls the full gradient
energy of its cutoff by the cutoff error alone.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open PoincareMT.LeviCivitaData.Dirichlet UniformSpace
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))

variable {u w : X → ℝ} {Ω : Set X}

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
private theorem poincare_point (D : LeviCivitaData g)
    (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w) {L : ℝ} (x : X)
    (hΔ : w x ≠ 0 → 1 ≤ D.laplacian u x)
    (hg : w x ≠ 0 → g.tangentNorm x (D.gradient u x) ≤ L) :
    w x * w x ≤ (4*L^2) * g.inner x (D.gradient w x) (D.gradient w x) +
      2 * (w x * w x * D.laplacian u x +
      g.inner x (D.gradient (fun y => w y * w y) x) (D.gradient u x)) := by
  let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [D.gradient_mul ((hw x).mdifferentiableAt (by simp))
    ((hw x).mdifferentiableAt (by simp))]
  simp only [map_add,map_smul,smul_apply,smul_eq_mul,add_apply]
  have h : 0 ≤ g.inner x (D.gradient w x) (D.gradient w x) :=
    real_inner_self_nonneg (x := D.gradient w x)
  by_cases hx : w x = 0
  · simp only [hx,zero_mul,add_zero,mul_zero]
    exact mul_nonneg (by positivity) h
  have hp : |g.inner x (D.gradient w x) (D.gradient u x)| ≤
      ‖D.gradient w x‖ * L :=
    (abs_real_inner_le_norm (D.gradient w x) (D.gradient u x)).trans
      (mul_le_mul_of_nonneg_left (hg hx) (norm_nonneg _))
  have hm : -(w x * g.inner x (D.gradient w x) (D.gradient u x)) ≤
      |w x| * (‖D.gradient w x‖ * L) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  have he : g.inner x (D.gradient w x) (D.gradient w x) = ‖D.gradient w x‖^2 :=
    real_inner_self_eq_norm_sq (D.gradient w x)
  rw [he]
  nlinarith only [hm,sq_nonneg (|w x|-2*L*‖D.gradient w x‖),sq_abs (w x),
    mul_le_mul_of_nonneg_left (hΔ hx) (mul_self_nonneg (w x))]

theorem potential_poincare (D : LeviCivitaData g)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) {L : ℝ}
    (hΔ : ∀ x ∈ Ω, 1 ≤ D.laplacian u x)
    (hg : ∀ x ∈ Ω, g.tangentNorm x (D.gradient u x) ≤ L) :
    HasTestPoincare D Ω (4*L^2) := by
  intro q
  let F := fun y => q y * q y
  have hF : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ F := q.smooth.mul q.smooth
  have hc : HasCompactSupport F := q.hasCompactSupport.mul_right
  have he : ‖testToL2 D Ω q‖^2 = ∫ y, F y ∂g.volumeMeasure := by
    rw [← real_inner_self_eq_norm_sq,testToL2_inner]
  have hp (x : X) (hx : q x ≠ 0) : x ∈ Ω :=
    q.support_subset (subset_tsupport _ (show x ∈ Function.support (q : X → ℝ) from hx))
  have h₁ := D.integrable_mul_laplacian hF hu hc
  have h₂ := D.integrable_inner_gradient hF hu hc
  have h₃ : Integrable (fun x => F x * D.laplacian u x +
      g.inner x (D.gradient F x) (D.gradient u x)) g.volumeMeasure := h₁.add h₂
  have h := integral_mono (hF.continuous.integrable_of_hasCompactSupport hc)
    (((q.integrable_gradient q).const_mul (4*L^2)).add ((h₁.add h₂).const_mul 2))
    (fun x => poincare_point D q.smooth x (fun hx => hΔ x (hp x hx)) (fun hx => hg x (hp x hx)))
  rw [he]
  simp only [Pi.add_apply] at h
  rw [integral_add ((q.integrable_gradient q).const_mul _) (h₃.const_mul _),
    integral_const_mul,integral_const_mul,integral_add h₁ h₂,
    D.integral_mul_laplacian hF hu hc,neg_add_cancel,mul_zero,add_zero] at h
  exact h

theorem cutoff_energy (D : LeviCivitaData g) (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w)
    {χ : X → ℝ} (hχ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hn : ∀ x ∈ tsupport χ, 0 ≤ w x) (hΔ : ∀ x ∈ tsupport χ, 0 ≤ D.laplacian w x) :
    (∫ x, g.inner x (D.gradient (fun y => χ y * w y) x)
      (D.gradient (fun y => χ y * w y) x) ∂g.volumeMeasure) ≤
      ∫ x, w x^2 * g.inner x (D.gradient χ x) (D.gradient χ x) ∂g.volumeMeasure := by
  let q := fun y => χ y * w y
  let Q := fun y => χ y * q y
  have hq : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ q := hχ.mul hw
  have hQ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ Q := hχ.mul hq
  have hcomp : HasCompactSupport Q := hc.mul_right
  have hnn : 0 ≤ ∫ x, Q x * D.laplacian w x ∂g.volumeMeasure := by
    apply integral_nonneg
    intro x
    change 0 ≤ Q x * D.laplacian w x
    by_cases hx : x ∈ tsupport χ
    · unfold Q q
      rw [← mul_assoc]
      exact mul_nonneg (mul_nonneg (mul_self_nonneg _) (hn x hx)) (hΔ x hx)
    · simp [Q,image_eq_zero_of_notMem_tsupport hx]
  rw [D.integral_mul_laplacian hQ hw hcomp,neg_nonneg] at hnn
  have he (x : X) : w x^2 * g.inner x (D.gradient χ x) (D.gradient χ x) =
      g.inner x (D.gradient q x) (D.gradient q x) -
      g.inner x (D.gradient Q x) (D.gradient w x) := by
    rw [D.gradient_mul ((hχ x).mdifferentiableAt (by simp))
      ((hq x).mdifferentiableAt (by simp))]
    unfold q
    rw [D.gradient_mul ((hχ x).mdifferentiableAt (by simp))
      ((hw x).mdifferentiableAt (by simp))]
    simp only [map_add,map_smul,smul_apply,smul_eq_mul,add_apply,g.symm x (D.gradient w x)
      (D.gradient χ x)]
    ring
  simp_rw [he]
  rw [integral_sub (D.integrable_inner_gradient hq hq hc.mul_right)
    (D.integrable_inner_gradient hQ hw hcomp)]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right hnn)

end CheegerColding.ConePotential
