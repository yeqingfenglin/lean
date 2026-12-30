import KahlerRigidity.VectorApproximation

/-!
# Stability of the local energy approximation under finite sums
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


variable {Ω : Set X} {C : ℝ}

variable (B : MeasurableFrame g)

theorem massPair_add (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hW : MemLp (B.weighted θ W) 2 g.volumeMeasure)
    (hA : MemLp (B.weighted θ A) 2 g.volumeMeasure) :
    massPair g θ (V+W) A = massPair g θ V A + massPair g θ W A := by
  unfold massPair
  rw [← integral_add (weighted_integrable B hV hA) (weighted_integrable B hW hA)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,map_add,add_apply,add_mul]

theorem massPair_sub (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hW : MemLp (B.weighted θ W) 2 g.volumeMeasure)
    (hA : MemLp (B.weighted θ A) 2 g.volumeMeasure) :
    massPair g θ (V-W) A = massPair g θ V A - massPair g θ W A := by
  unfold massPair
  rw [← integral_sub (weighted_integrable B hV hA) (weighted_integrable B hW hA)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply,map_sub,sub_apply,sub_mul]

omit [MeasurableSpace X] [BorelSpace X] in
theorem inner_add_bound (g : RiemannianMetric m X) (x : X) (u v : TX x) :
    g.inner x (u+v) (u+v) ≤ 2*g.inner x u u + 2*g.inner x v v := by
  have hh := UniformWeight.inner_nonneg g x (u-v)
  simp only [map_sub,sub_apply,map_add,add_apply] at hh ⊢
  linarith only [hh]

theorem massPair_double (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hW : MemLp (B.weighted θ W) 2 g.volumeMeasure) :
    massPair g θ (V+W) (V+W) ≤ 2*massPair g θ V V + 2*massPair g θ W W := by
  have h : MemLp (B.weighted θ (V+W)) 2 g.volumeMeasure := by
    rw [B.weighted_add]
    exact hV.add hW
  unfold massPair
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((weighted_integrable B hV hV).const_mul _)
      ((weighted_integrable B hW hW).const_mul _)]
  refine integral_mono (weighted_integrable B h h)
    (((weighted_integrable B hV hV).const_mul _).add
      ((weighted_integrable B hW hW).const_mul _)) ?_
  intro x
  simpa only [Pi.add_apply,add_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (inner_add_bound g x (V x) (W x)) (Real.exp_pos (-θ x)).le

theorem approximable_add (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : Approximable K B θ V) (hW : Approximable K B θ W) :
    Approximable K B θ (V+W) := by
  refine ⟨by rw [B.weighted_add]; exact hV.1.add hW.1,fun ε hε => ?_⟩
  obtain ⟨F,hF,cF,hmF,htF⟩ := hV.2 (ε/4) (by positivity)
  obtain ⟨G,hG,cG,hmG,htG⟩ := hW.2 (ε/4) (by positivity)
  refine ⟨F+G,fun x => (hF x).add_section (hG x),cF.add cG,?_⟩
  rw [show V+W-(F+G) = V-F+(W-G) by abel]
  have hm := smooth_sub_mem B hθ hV.1 hF cF
  have hn := smooth_sub_mem B hθ hW.1 hG cG
  constructor
  · exact (massPair_double B hm hn).trans (by linarith only [hmF,hmG])
  intro Z hZ cZ
  have ht := B.weighted_mem hθ.continuous (weightedLaplacian_smooth K hθ hZ)
    (weightedLaplacian_support K θ hZ cZ)
  rw [massPair_add B hm hn ht]
  have h (a b C : ℝ) (ha : a^2 ≤ ε/4*C) (hb : b^2 ≤ ε/4*C) : (a+b)^2 ≤ ε*C := by
    nlinarith only [ha,hb,sq_nonneg (a-b)]
  exact h _ _ _ (htF Z hZ cZ) (htG Z hZ cZ)

theorem approximable_zero (θ : X → ℝ) : Approximable K B θ 0 := by
  have h : B.weighted θ 0 = 0 := by ext; simp [MeasurableFrame.weighted]
  have hc : HasCompactSupport (0 : TM) := by
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty fun x hx =>
      (hx rfl).elim
  refine ⟨by rw [h]; exact MemLp.zero,fun ε hε =>
    ⟨0,fun _ => Bundle.contMDiffAt_zeroSection _ _,hc,?_,?_⟩⟩
  · simpa [massPair] using hε.le
  intro W hW cW
  simpa [massPair] using mul_nonneg hε.le (dirPair_nonneg K θ W)

theorem approximable_sum {ι : Type*} (s : Finset ι) {U : ι → TM}
    (hθ : ContMDiff Iᵣ R ∞ θ) (hU : ∀ i, Approximable K B θ (U i)) :
    Approximable K B θ (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact approximable_zero K B θ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact approximable_add K B hθ (hU a) ih

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
