import Applications.ConePotentialScaling
import PoincareLib.Geometry.Riemannian.Heat.Energy.Cutoff

/-!
# Cutoffs at arbitrary positive scales by constant rescaling of the metric
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open PoincareMT.LeviCivitaData.Dirichlet
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))


omit [MeasurableSpace X] [BorelSpace X] in
theorem ball_cutoff (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : ∀ y v, 0 ≤ D.ricci y v v) (p : X) {R : ℝ} (hR : 0 < R) :
    ∃ χ : X → ℝ, ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x, (g.edist p x).toReal ≤ R → χ x = 1) ∧
      (tsupport χ ⊆ {x | (g.edist p x).toReal ≤ 5 * R}) ∧
      (∀ x, g.inner x (D.gradient χ x) (D.gradient χ x) ≤
        (heatCutoffConstant / R) ^ 2) := by
  let M : RicciModel m 0 X :=
    { g := g
      D := D
      complete := hc
      intrinsic := hd
      nonneg := le_rfl
      ricci := fun x v => by simpa using hb x v }
  let c := pow_pos (inv_pos.mpr hR) 2
  let G := rescaledMetric g (R⁻¹ ^ 2) c
  let D' := rescaledMetric_connection g D (R⁻¹ ^ 2) c
  let r : Ioi (0:ℝ) := ⟨R,hR⟩
  have hc' : MetricComplete G := by
    have hp := M.scaled_proper r
    let _ := M.scaledSpace r
    let _ : ProperSpace X := hp
    exact (inferInstance : CompleteSpace X)
  obtain ⟨χ,hχ,hcχ,hr,hi,ho,hg⟩ := D'.exists_intrinsic_ball_cutoff hc' p le_rfl
  have he (x : X) : (G.edist p x).toReal = (g.edist p x).toReal / R := by
    unfold G
    rw [rescaledMetric_edist,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (by positivity),div_eq_inv_mul]
  refine ⟨χ,hχ,hcχ,hr,?_,?_,?_⟩
  · intro x hx
    apply hi
    rw [he,div_le_one hR]
    exact hx
  · intro x hx
    have h : (G.edist p x).toReal ≤ 5 * 1 := ho hx
    rw [he,mul_one,div_le_iff₀ hR] at h
    exact h
  · intro x
    have hgrad : D'.gradient χ x = R^2 • D.gradient χ x := by
      apply (G.inner_isInvertible x).injective
      ext v
      rw [D'.inner_gradient]
      unfold G
      rw [rescaledMetric_inner,map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
      field_simp
    have h : G.inner x (D'.gradient χ x) (D'.gradient χ x) ≤
        (heatCutoffConstant / 1)^2 := hg x
    unfold G at h
    simp only [hgrad,rescaledMetric_inner,map_smul,smul_apply,smul_eq_mul,div_one] at h
    field_simp at h ⊢
    linarith

end CheegerColding.ConePotential
