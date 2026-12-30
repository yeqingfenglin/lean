import Applications.ConeProperWeight
import Applications.ConeProperTransfer
import Applications.ConePoleNormalize

/-!
# Separation and growth on the two selected scales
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

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {d : ℕ} {H V Z E : ℝ} {χ ℓ : X → ℝ} {f : X → ℂ}


omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem separate [ProperSpace X]
    (hw : LogWeight K p R (2*T) w)
    (hR : 0 < R) (hT : 1 < T) (hx : dist p x = R)
    (hc : 0 < c) (hs : c*R ≤ s) (hs' : s ≤ R/12)
    (hH : 0 < H) (hmean : LocalMean n g.volumeMeasure H)
    (hV : 0 < V) (hv : ∀ r : ℝ, 0 < r → g.volumeMeasure.real (ball p r) ≤ V*r^(2*n))
    (hE : 0 < E) (hA : 0 < A) (hd : A ≤ d) (hC : 0 < C)
    (ht : 0 < t) (ht' : t ≤ 1/10)
    (hq : H*(Real.exp (11*A/10000) * E) ≤ (1/100)^(2*n) * (1/4)^2)
    (htest : H * (Real.exp (A * Real.log 4 + polePower n * Real.log ((1+C)*t)) * E) ≤
        (c*t)^(2*n) * (1/4)^2)
    (hχ : Cutoff D x s χ)
    (hl : ∀ y, ℓ y ≤ 0)
    (hl' : ∀ y, dist x y ≤ s/10 → ℓ y ≤ Real.log (t+C*(dist x y/s)^2))
    (h : Approximation n g.volumeMeasure univ R E f χ (combined n A w ℓ)) :
    (1:ℝ)/2 ≤ ‖f x - f p‖ ∧
      (∀ y, dist p y ≤ R → ‖f y‖ ≤ growthBound n d H E V) ∧
      (∀ y, dist p y ≤ R*T → ‖f y‖ ≤ growthBound n d H E V * T^d) := by
  let _ := g.volumeMeasure_isLocallyFinite
  have h₀ : ‖f p‖ ≤ 1/4 := by
    refine h.at_center hχ.smooth.continuous hH hmean hR hq (subset_univ _) ?_ ?_
    · intro y hy
      have he := hw.near y (by rw [mem_ball,dist_comm] at hy; linarith)
      have hh := mul_nonpos_of_nonneg_of_nonpos (polePower_pos n).le (hl y)
      unfold combined
      linarith only [mul_le_mul_of_nonneg_left he hA.le,hh]
    · intro y hy
      exact hχ.zero y (by linarith only [hx,hs',hR,mem_ball.mp hy,dist_triangle x y p,dist_comm p x])
  have h₁ : ‖f x - 1‖ ≤ 1/4 := by
    refine h.at_pole hχ.smooth.continuous hH hmean hR hc hC ht ht' htest hs
      (subset_univ _) (fun y hy => hχ.one y
        (by linarith only [hy,dist_nonneg (x:=x) (y:=y)])) ?_
    intro y hy
    have he := hw.upper 1 ⟨le_rfl,by linarith⟩ y
      (by linarith only [hx,hs',hR,hy,dist_triangle p x y])
    rw [one_pow,mul_one] at he
    exact add_le_add (mul_le_mul_of_nonneg_left he hA.le)
      (mul_le_mul_of_nonneg_left (hl' y hy) (polePower_pos _).le)
  have hscale (r : ℝ) (hr : r ∈ Icc 1 T) (y : X) (hy : dist p y ≤ R*r) :
      ‖f y‖ ≤ growthBound n d H E V * r^d := by
    refine finite_scale_bound h hχ.smooth.continuous hχ.range hH hmean hE hV hv hR hr.1 hd ?_ hy
    intro z hz
    have he := hw.upper (2*r) ⟨by linarith only [hr.1],by linarith only [hr.2]⟩ z (by
      rw [mem_ball,dist_comm] at hz
      linarith)
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (polePower_pos n).le (hl z))).trans (mul_le_mul_of_nonneg_left he hA.le)
  refine ⟨?_,fun y hy => ?_,hscale T ⟨hT.le,le_rfl⟩⟩
  · have h₂ := norm_sub_norm_le (1:ℂ) (f x)
    rw [norm_one,norm_sub_rev] at h₂
    linarith only [h₀,h₁,h₂,norm_sub_norm_le (f x) (f p)]
  · simpa only [one_pow,mul_one] using hscale 1 ⟨le_rfl,hT.le⟩ y (by simpa using hy)

end AtInfinity

end CheegerColding.ConePotential
