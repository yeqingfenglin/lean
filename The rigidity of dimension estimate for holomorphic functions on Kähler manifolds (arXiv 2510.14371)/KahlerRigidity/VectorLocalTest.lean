import KahlerRigidity.VectorApproximationSum
import KahlerRigidity.VectorEnergy
import KahlerRigidity.VectorSolution

/-!
# Local testing of the weak weighted equation

Near the compact set where a cutoff is supported, the field agrees
almost everywhere with a finite sum of Sobolev coefficients times
smooth compactly supported fields.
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

variable (B : MeasurableFrame g) {S : Set X}
  {U Z : (x : X) → TangentSpace (𝓡 m) x} {χ : X → ℝ}

theorem approximable_near [ConnectedSpace X] (hm : 0 < m)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hw : WeakField K θ V) (hS : IsCompact S) :
    ∃ U : TM, Approximable K B θ U ∧ ∀ᵐ x ∂g.volumeMeasure, x ∈ S → V x = U x := by
  obtain ⟨Ω,k,F,a,_,_,hf,h⟩ := local_energy_decomposition K hm B hθ hV hw S hS
  let P := fun i => (fun x => toL2 D Ω (a i) x) • F i
  have hp (i) : Approximable K B θ (P i) :=
    scalar_approximable K B hθ (hf i).1 (hf i).2 (a i)
  refine ⟨_,approximable_sum K B Finset.univ hθ hp,?_⟩
  filter_upwards [h] with x hx
  intro hx'
  rw [hx hx',Finset.sum_apply]
  rfl

theorem local_zero (hw : WeakField K θ V)
    (he : ∀ᵐ x ∂g.volumeMeasure, x ∈ S → V x = U x)
    (hW : ContMDiff Iᵣ IT ∞ (T% W)) (cW : HasCompactSupport W) (hs : tsupport W ⊆ S) :
    massPair g θ U (weightedLaplacian K θ W) = 0 := by
  refine Eq.trans (integral_congr_ae ?_) (hw W hW cW)
  filter_upwards [he] with x hx
  by_cases hx' : x ∈ S
  · rw [hx hx']
  have hn : x ∉ tsupport W := fun h => hx' (hs h)
  simp [weightedLaplacian,nabla_zero K hW hn,dbar_zero K hW hn]

omit [MeasurableSpace X] [BorelSpace X] [IsManifold (𝓡 m) ∞ X] in
theorem scalar_support (χ : X → ℝ) (W : TM) : tsupport (χ • W) ⊆ tsupport χ := by
  apply closure_mono
  intro x hx h
  exact hx (by change χ x • W x = 0; rw [h,zero_smul])

theorem cutoff_pair (g : RiemannianMetric m X)
    (he : ∀ᵐ x ∂g.volumeMeasure, x ∈ tsupport χ → V x = U x)
    (hz : ∀ x ∈ tsupport Z, χ x = 1) :
    massPair g θ V Z = massPair g θ U Z ∧ massPair g θ A Z = massPair g θ (χ • A) Z := by
  constructor
  · apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases h : x ∈ tsupport Z
    · have hs : x ∈ tsupport χ := subset_tsupport _ (by
        change χ x ≠ 0
        rw [hz x h]; exact one_ne_zero)
      rw [hx hs]
    simp [image_eq_zero_of_notMem_tsupport h]
  · apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ tsupport Z
    · rw [show (χ • A) x = χ x • A x by rfl,hz x h,one_smul]
    simp [image_eq_zero_of_notMem_tsupport h]

theorem cutoff_majorant {b : ℝ} (hb : 0 ≤ b)
    (hχ : ∀ x, g.inner x (D.gradient χ x) (D.gradient χ x) ≤ b)
    (he : ∀ᵐ x ∂g.volumeMeasure, x ∈ tsupport χ → V x = U x) (θ : X → ℝ) (A : TM) :
    ∀ᵐ x ∂g.volumeMeasure,
      g.inner x (D.gradient χ x) (D.gradient χ x) * g.inner x (A x) (A x) *
        Real.exp (-θ x) ≤ 2*b * (g.inner x (V x) (V x) * Real.exp (-θ x) +
          g.inner x ((U-A) x) ((U-A) x) * Real.exp (-θ x)) := by
  filter_upwards [he] with x hx
  have h₁ := UniformWeight.inner_nonneg g x (V x)
  have h₂ := UniformWeight.inner_nonneg g x ((U-A) x)
  by_cases hs : x ∈ tsupport χ
  · have ht := inner_add_bound g x (V x) (-(U x - A x))
    rw [hx hs,show U x + -(U x - A x) = A x by abel] at ht
    simp only [map_neg,neg_apply,neg_neg] at ht
    rw [hx hs,Pi.sub_apply]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hχ x) ht (UniformWeight.inner_nonneg _ _ _) hb)
      (Real.exp_pos (-θ x)).le)
    exact le_of_eq (by ring)
  rw [D.gradient_eq_zero_of_notMem_tsupport hs,map_zero,zero_mul,zero_mul]
  positivity

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
