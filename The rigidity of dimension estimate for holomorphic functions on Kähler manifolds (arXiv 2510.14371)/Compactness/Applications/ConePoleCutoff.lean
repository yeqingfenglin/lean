import Applications.ConePole
import Applications.ConePotentialImprove
import Applications.ConeShellBasic
import CheegerColding.SmoothBallCutoff

/-!
# Quantitative cutoff for promotion from a child shell

The transition lies between s/4 and s/3. This leaves enough separation
from the original center to absorb the error in its radial potential.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

open UniformWeight RiemannianMetric

variable {q x : X} {R r s a c A B L C M ε : ℝ} {u χ φ : X → ℝ} {f : X → ℂ}


def cutoffCost := (96*fixedProfile.L)^2

theorem cutoffCost_pos : 0 < cutoffCost := by
  have := fixedProfile.pos
  unfold cutoffCost
  positivity

structure Cutoff (D : LeviCivitaData g) (x : X) (s : ℝ) (χ : X → ℝ) : Prop where
  smooth : ContMDiff Iᵣ IR ∞ χ
  range : ∀ y, χ y ∈ Icc 0 1
  one : ∀ y, dist x y ≤ s/4 → χ y = 1
  zero : ∀ y, s/3 ≤ dist x y → χ y = 0
  gradient : ∀ y, g.inner y (D.gradient χ y) (D.gradient χ y) ≤ cutoffCost/s^2

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem gradient_scale {t : ℝ} (ht : 0 < t) (D : LeviCivitaData g)
    (χ : X → ℝ) (y : X) :
    let G := rescaledMetric g (t⁻¹ ^ 2) (pow_pos (inv_pos.mpr ht) 2)
    let D' := rescaledMetric_connection g D (t⁻¹ ^ 2) (pow_pos (inv_pos.mpr ht) 2)
    G.inner y (D'.gradient χ y) (D'.gradient χ y) =
      t^2 * g.inner y (D.gradient χ y) (D.gradient χ y) := by
  intro G D'
  have hgrad : D'.gradient χ y = t^2 • D.gradient χ y := by
    apply (G.inner_isInvertible y).injective
    ext v
    rw [D'.inner_gradient]
    unfold G
    rw [rescaledMetric_inner,map_smul,smul_apply,smul_eq_mul,D.inner_gradient]
    field_simp
  unfold G
  simp only [hgrad,rescaledMetric_inner,map_smul,smul_apply,smul_eq_mul]
  field_simp

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X] in
private theorem normalized_cutoff (P : RicciModel m 0 X) (x : X) :
    letI := P.charts
    letI := P.smooth
    ∃ χ : X → ℝ, ContMDiff Iᵣ IR ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ closedBall x (12+3) ∧ (∀ y, χ y ∈ Icc 0 1) ∧
      (∀ y ∈ closedBall x 12, χ y = 1) ∧
      ∀ y, P.g.inner y (P.D.gradient χ y) (P.D.gradient χ y) ≤ (2*fixedProfile.L)^2 := by
  let _ := P.connected
  let _ := P.charts
  let _ := P.smooth
  let _ := P.proper
  obtain ⟨χ,hχ,hc,ho,hr,hi,hg⟩ := fixedProfile.smooth_cutoff P.D P.intrinsic x 12
  refine ⟨χ,hχ,hc,ho,hr,hi,fun y => ?_⟩
  have hn : 0 ≤ P.g.inner y (P.D.gradient χ y) (P.D.gradient χ y) := by
    by_cases hz : P.D.gradient χ y = 0
    · simp [hz]
    exact (P.g.pos y _ hz).le
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hg y) 2
  change (Real.sqrt (P.g.inner y (P.D.gradient χ y) (P.D.gradient χ y)))^2 ≤ _ at hh
  rw [Real.sq_sqrt hn] at hh
  exact hh

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoff_exists (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (x : X) (hs : 0 < s) :
    ∃ χ : X → ℝ, Cutoff D x s χ := by
  let Q := coneModel K hc hd hb
  let t : Ioi (0:ℝ) := ⟨s/48,show 0 < s/48 by positivity⟩
  let P := scaled Q t
  have he (y : X) : @dist _ (Q.scaledSpace t).toPseudoMetricSpace.toDist y x = dist x y/(s/48) :=
    (Q.scaled_dist t y x).trans (by rw [dist_comm])
  obtain ⟨χ,hχ,-,ho,hr,hi,hg⟩ := @normalized_cutoff m X (Q.scaledSpace t) P x
  refine ⟨χ,hχ,hr,?_,?_,?_⟩
  · intro y hy
    apply hi
    change @dist _ (Q.scaledSpace t).toPseudoMetricSpace.toDist y x ≤ 12
    rw [he,div_le_iff₀ (by positivity)]
    linarith
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have h' : @dist _ (Q.scaledSpace t).toPseudoMetricSpace.toDist y x ≤ 12+3 := ho h
    rw [he,div_le_iff₀ (by positivity)] at h'
    linarith
  · intro y
    have h := (gradient_scale (show 0 < s/48 by positivity) D χ y).symm.trans_le (hg y)
    rw [cutoffCost,le_div_iff₀ (by positivity)]
    linarith only [h]

end ConePole

end CheegerColding.ConePotential
