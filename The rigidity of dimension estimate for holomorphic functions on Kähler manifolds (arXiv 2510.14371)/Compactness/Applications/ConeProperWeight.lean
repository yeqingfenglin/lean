import Applications.ConeProperExtension
import Applications.ConeProperCost
import Applications.ConePoleTesting

/-!
# Adding a local pole to the global logarithmic weight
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


namespace AtInfinity

open KahlerRigidity.Richberg ConePole

variable {K} {p x y : X} {R S δ T t s A c C : ℝ} {u w : X → ℝ}


def combined (n : ℕ) (A : ℝ) (w ℓ : X → ℝ) (z : X) :=
  A*w z + polePower n * ℓ z

variable {ℓ χ : X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem combined_positive (hw : LogWeight K p R T w)
    (hR : 0 < R) (hx : dist p x = R)
    (hc : 0 < c) (hs : c*R ≤ s) (hs' : s ≤ R/12)
    (hC : 0 < C) (hA : 0 < A) (hA' : 16*(1 + polePower n * C/c^2) ≤ A)
    (hℓ : ContMDiff Iᵣ IR ∞ ℓ) (hz : ∀ z, s/4 ≤ dist x z → ℓ z = 0)
    (ht : ∀ z v, -C/s^2*g.inner z v v ≤ K.planeTrace ℓ z v)
    (hχ : Cutoff D x s χ) :
    ContMDiff Iᵣ IR ∞ (combined n A w ℓ) ∧
    (∀ z v, v ≠ 0 → 0 < K.planeTrace (combined n A w ℓ) z v) ∧
    (∀ z, D.gradient χ z ≠ 0 → ∀ v,
      (1/R^2)*g.inner z v v ≤ K.planeTrace (combined n A w ℓ) z v) := by
  have ha : ContMDiff Iᵣ IR ∞ (fun z => A*w z) := contMDiff_const.mul hw.smooth
  have hb : ContMDiff Iᵣ IR ∞ (fun z => polePower n * ℓ z) := contMDiff_const.mul hℓ
  have hp := polePower_pos n
  have hmid (z : X) (h : dist p z ≤ 2*R) (v : TX z) :
      (1/R^2)*g.inner z v v ≤ K.planeTrace (combined n A w ℓ) z v := by
    unfold combined
    rw [K.planeTrace_add (Eventually.of_forall ha) (Eventually.of_forall hb),
      planeTrace_scale,planeTrace_scale]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hw.levi z h v) hA.le)
      (mul_le_mul_of_nonneg_left (ht z v) hp.le))
    have h₁ : polePower n * C / s^2 ≤ (polePower n * C / c^2)/R^2 := by
      rw [div_div,← mul_pow]
      exact div_le_div_of_nonneg_left (mul_pos hp hC).le (by positivity)
        (pow_le_pow_left₀ (mul_pos hc hR).le hs 2)
    have h₂ : 1/R^2 + polePower n * C / s^2 ≤ A/(16*R^2) := by
      refine (add_le_add_right h₁ _).trans ?_
      rw [← add_div,← div_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have hn := inner_nonneg g z v
    have h₃ := mul_le_mul_of_nonneg_right h₂ hn
    rw [add_mul] at h₃
    rw [neg_div,neg_mul,mul_neg,← mul_assoc (polePower n),← mul_div_assoc,
      ← mul_assoc A,← mul_div_assoc,mul_one]
    linarith only [h₃]
  refine ⟨ha.add hb,?_,?_⟩
  · intro z v hv
    rcases le_or_gt (dist p z) (2*R) with h|h
    · exact lt_of_lt_of_le (mul_pos (by positivity) (g.pos z v hv)) (hmid z h v)
    have hd : s/4 < dist x z := by linarith only [hx,hs',h,hR,dist_triangle p x z]
    have he : combined n A w ℓ =ᶠ[𝓝 z] fun y => A*w y := by
      filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
        (lt_mem_nhds hd)] with y hy
      rw [combined,hz y (show s/4 < dist x y from hy).le,mul_zero,add_zero]
    rw [K.planeTrace_local he,planeTrace_scale]
    exact mul_pos hA (hw.strict z v hv)
  · intro z hg
    have hz := cutoff_transition hχ hg
    exact hmid z (by linarith only [hz.2,hx,hs',dist_triangle p x z,hR])

omit [MeasurableSpace X] [BorelSpace X] in
theorem combined_transition (hw : LogWeight K p R T w)
    (hR : 0 < R) (hx : dist p x = R) (hs' : s ≤ R/12)
    (hA : 0 < A) (hz : ∀ z, s/4 ≤ dist x z → ℓ z = 0)
    (z : X) (h₁ : s/4 ≤ dist x z) (h₂ : dist x z ≤ s/3) :
    14*A/10000 ≤ combined n A w ℓ z := by
  have hl : 7*R/10 ≤ dist p z := by
    linarith only [hx,h₂,hs',hR,dist_triangle_right p x z]
  have hu : dist p z ≤ 2*R := by
    linarith only [hx,h₂,hs',hR,dist_triangle p x z]
  rw [combined,hz z h₁,mul_zero,add_zero]
  linarith only [mul_le_mul_of_nonneg_left (hw.far z hl hu) hA.le]

end AtInfinity

end CheegerColding.ConePotential
