import Applications.ConeVectorCost

/-!
# Removing the weight on the comparison ball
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
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


set_option quotPrecheck false
local notation "TM" => (∀ x : X, TangentSpace (𝓡 (m+1)) x)
local notation "IT" => ((𝓡 (m+1)).prod (𝓡 (m+1)))

namespace RadialField

open VectorWeight ConePole

variable {p x y : X} {R δ a ε : ℝ} {u θ χ : X → ℝ}


variable {K}

theorem transfer_bound {V : TM} (hR : 0 < R) (hχ : Cutoff D p (R/2) χ)
    (hw : Adapted K p R a θ)
    {M : ℝ} (hi : Integrable (fun x =>
      g.inner x (V x - (χ • D.gradient u) x) (V x - (χ • D.gradient u) x) *
        Real.exp (-θ x)) g.volumeMeasure)
    (he : (∫ x, g.inner x (V x - (χ • D.gradient u) x)
      (V x - (χ • D.gradient u) x) * Real.exp (-θ x) ∂g.volumeMeasure) ≤ M) :
    IntegrableOn (fun x => g.inner x (V x - D.gradient u x) (V x - D.gradient u x))
      (ball p (R/16)) g.volumeMeasure ∧
    (∫ x in ball p (R/16), g.inner x (V x - D.gradient u x)
      (V x - D.gradient u x) ∂g.volumeMeasure) ≤ M := by
  let F := fun x => g.inner x (V x - (χ • D.gradient u) x)
      (V x - (χ • D.gradient u) x) * Real.exp (-θ x)
  let H := fun x => g.inner x (V x - D.gradient u x) (V x - D.gradient u x)
  let S := ball p (R/16)
  have hpos (x : X) : 0 ≤ F x :=
    mul_nonneg (UniformWeight.inner_nonneg _ _ _) (Real.exp_pos _).le
  have hχ' (x) (hx : x ∈ S) : (χ • D.gradient u) x = D.gradient u x := by
    rw [Pi.smul_apply',hχ.one,one_smul]
    change x ∈ ball p (R/16) at hx
    rw [mem_ball,dist_comm] at hx
    linarith
  have heq (x) (hx : x ∈ S) : F x * Real.exp (θ x) = H x := by
    unfold F H
    rw [hχ' x hx,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have hle (x) (hx : x ∈ S) : H x ≤ F x := by
    rw [← heq x hx]
    exact mul_le_of_le_one_right (hpos x) (Real.exp_le_one_iff.mpr (hw.core x hx))
  have hH : IntegrableOn H S g.volumeMeasure := by
    have hm : AEStronglyMeasurable H (g.volumeMeasure.restrict S) := by
      refine (hi.aestronglyMeasurable.restrict.mul
        hw.smooth.continuous.rexp.aestronglyMeasurable).congr ?_
      exact (ae_restrict_mem measurableSet_ball).mono heq
    apply hi.integrableOn.mono' hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ H x from UniformWeight.inner_nonneg _ _ _)]
    exact hle x hx
  exact ⟨hH, (setIntegral_mono_on hH hi.integrableOn measurableSet_ball hle).trans
    ((setIntegral_le_integral hi (Eventually.of_forall hpos)).trans he)⟩

theorem radial_volume [ConnectedSpace X] (K : ParallelComplexStructure D)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (hR : 0 < R) :
    g.volumeMeasure.real (ball p R) ≤ (16:ℝ)^(m+1) * g.volumeMeasure.real (ball p (R/16)) := by
  let M := coneModel K hc hd hb
  have hr : 0 < R/16 := by positivity
  have h := BlowDown.ratio_antitone M p hr hR (by linarith)
  have h' := (div_le_div_iff₀ (pow_pos hR _) (pow_pos hr _)).mp h
  apply le_of_mul_le_mul_right _ (pow_pos hr (m+1))
  change M.volume.real (ball p R) * _ ≤ (16:ℝ)^(m+1) * M.volume.real (ball p (R/16)) * _
  rw [mul_comm ((16:ℝ)^(m+1)),mul_assoc,← mul_pow,show 16*(R/16) = R by ring]
  exact h'

end RadialField
end CheegerColding.ConePotential
