import KahlerRigidity.VectorLocalTest
import KahlerRigidity.VectorCutoff

/-!
# Caccioppoli inequality for tangent fields

Pairing the residual with the square-cutoff test costs its energy.
The localization identity bounds this energy in terms of the one
being estimated and the original weighted mass.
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
  {U Z : (x : X) → TangentSpace (𝓡 m) x} {χ : X → ℝ} {b ε : ℝ}


theorem absorb_energy {a c d s ε : ℝ} (hε : 0 < ε)
    (ha : a ≤ s + 2*d) (hc : c ≤ 2*a + 4*d) (hs : ((1/2)*s)^2 ≤ ε*c) :
    a ≤ 8*ε + 6*d := by
  apply le_of_mul_le_mul_left _ hε
  nlinarith only [mul_le_mul_of_nonneg_left ha hε.le,
    mul_le_mul_of_nonneg_left hc hε.le, hs,sq_nonneg (8*ε-s)]

theorem localized_dirPair [PreconnectedSpace X]
    (hθ : ContMDiff Iᵣ R ∞ θ) (hχ : ContMDiff Iᵣ R ∞ χ) (hb : 0 ≤ b)
    (hx : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hg : ∀ x, g.inner x (D.gradient χ x) (D.gradient χ x) ≤ b)
    (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure) (hw : WeakField K θ V)
    (hU : MemLp (B.weighted θ U) 2 g.volumeMeasure)
    (he : ∀ᵐ x ∂g.volumeMeasure, x ∈ tsupport χ → V x = U x)
    (hA : ContMDiff Iᵣ IT ∞ (T% A)) (cA : HasCompactSupport A)
    (hε : 0 < ε) (hm : massPair g θ (U-A) (U-A) ≤ ε)
    (ht : ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
      massPair g θ (U-A) (weightedLaplacian K θ W)^2 ≤ ε * dirPair K θ W W) :
    dirPair K θ (χ • A) (χ • A) ≤ 8*ε + 6*(2*b*(massPair g θ V V + ε)) := by
  have hR := smooth_sub_mem B hθ hU hA cA
  have hi := weighted_integrable B hV hV
  have hj := weighted_integrable B hR hR
  obtain ⟨h₁,h₂⟩ := dirPair_localize K hθ hχ hx hA cA ((hi.add hj).const_mul (2*b))
    (cutoff_majorant hb hg he θ A)
  obtain ⟨hx₁,cx₁⟩ := section_localize hχ hA cA
  obtain ⟨hx₂,cx₂⟩ := section_localize hχ hx₁ cx₁
  have ht' := ht _ hx₂ cx₂
  have ht'' := B.weighted_mem hθ.continuous (weightedLaplacian_smooth K hθ hx₂)
    (weightedLaplacian_support K θ hx₂ cx₂)
  have hz := local_zero K hw he hx₂ cx₂ (scalar_support χ _)
  have hG : massPair g θ A (weightedLaplacian K θ (χ • χ • A)) =
      1/2 * dirPair K θ A (χ • χ • A) := green K hθ hA hx₂ cx₂
  rw [massPair_sub B hU (B.weighted_mem hθ.continuous hA cA) ht'',hz,zero_sub,hG,neg_sq] at ht'
  have hh := absorb_energy hε h₁ h₂ ht'
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hj] at hh
  apply hh.trans
  gcongr
  · exact le_rfl
  · exact hm

theorem approximating_pair_bound (hθ : ContMDiff Iᵣ R ∞ θ)
    (hU : MemLp (B.weighted θ U) 2 g.volumeMeasure)
    (he : ∀ᵐ x ∂g.volumeMeasure, x ∈ tsupport χ → V x = U x)
    (hA : ContMDiff Iᵣ IT ∞ (T% A)) (cA : HasCompactSupport A)
    (hm : massPair g θ (U-A) (U-A) ≤ ε)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z)
    (hz : ∀ x ∈ tsupport Z, χ x = 1) :
    massPair g θ V Z ^ 2 ≤ 2*ε*massPair g θ Z Z + 2*massPair g θ (χ • A) Z ^ 2 := by
  have hR := smooth_sub_mem B hθ hU hA cA
  have hi := B.weighted_mem hθ.continuous hZ cZ
  have hh := (massPair_cauchy B hR hi).trans
    (mul_le_mul_of_nonneg_right hm (massPair_nonneg _ _ _))
  obtain ⟨hv,ha⟩ := cutoff_pair (A := A) (θ := θ) g he hz
  rw [massPair_sub B hU (B.weighted_mem hθ.continuous hA cA) hi] at hh
  rw [hv,← ha]
  nlinarith only [hh,sq_nonneg (massPair g θ U Z - 2*massPair g θ A Z)]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
