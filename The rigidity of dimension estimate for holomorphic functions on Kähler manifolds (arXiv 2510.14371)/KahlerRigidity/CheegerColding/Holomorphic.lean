import KahlerRigidity.CheegerColding.EuclideanBound
import KahlerRigidity.CheegerColding.Measured
import KahlerRigidity.CheegerColding.LimitFamily
import KahlerRigidity.Manifold

/-!
# Holomorphic functions on a Euclidean blow-down

The growth exponent doubles for products. Thus one scalar mean-value
theorem at order 2d suffices for the optimal dimension estimate at d.
We use the same subsequence and the same Euclidean coordinates for every
function and every product.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric

variable {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} {k d : ℕ}

theorem growth_mono {j : ℕ} (hd : d ≤ j) :
    growthSpace A p d ≤ growthSpace A p j := by
  intro f hf
  obtain ⟨ha,M,hM,hb⟩ := mem_growthSpace.mp hf
  refine mem_growthSpace.mpr ⟨ha,M,hM,fun y => (hb y).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hd) hM

theorem growth_mul {f g : X → ℂ} (hf : f ∈ growthSpace A p d) (hg : g ∈ growthSpace A p d) :
    f*g ∈ growthSpace A p (2*d) := by
  obtain ⟨ha,M,hM,hb⟩ := mem_growthSpace.mp hf
  obtain ⟨ha',N,hN,hb'⟩ := mem_growthSpace.mp hg
  refine mem_growthSpace.mpr ⟨A.mul_mem ha ha',M*N,mul_nonneg hM hN,fun y => ?_⟩
  rw [Pi.mul_apply,norm_mul,two_mul,pow_add,mul_mul_mul_comm M N]
  exact mul_le_mul (hb y) (hb' y) (norm_nonneg _) (by positivity)

namespace BlowDown

variable (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k)))

/-- Scalar stability expressed by the Euclidean mean-value property.
It contains no polynomiality, dimension or family compactness assertion. -/
def MeanStable (A : Subalgebra ℂ (X → ℂ)) (p : X) (j : ℕ) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℕ → X → ℂ, (∀ i, f i ∈ growthSpace A p j) →
    (∀ i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f i y‖ ≤ 1) →
    ∀ F : EuclideanSpace ℝ (Fin k) → ℂ, Continuous F →
      TendstoLocallyUniformly (fun i z => f i (D.sample (φ i) z)) F atTop → BallMeanValue F

variable {D}

theorem Measured.stable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    (M : D.Measured μ) (hf : ∀ y r, 0 < r → μ (ball y r) ≠ ⊤)
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hcont : ∀ g ∈ A, Continuous g) (hm : D.MeanDefect μ A p d) :
    D.MeanStable A p d := by
  intro φ hφ f hg hn F hF ha
  exact ⟨hF,M.ball_identity hf hc h hcont hm hφ hg hn ha hF⟩

/-- The real-dimension estimate behind Theorem 1.8. It also covers k = 0,
and requires no construction of complex coordinates on the limit. -/
theorem dimension_bound [ProperSpace X] (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k)))
    (hc : UniformGradient A) (h : ∀ x, ThreeCircle x A)
    (hcont : ∀ g ∈ A, Continuous g) (hm : D.MeanStable A p (2*d)) :
    Module.finrank ℂ (growthSpace A p d) ≤ (k/2+d).choose d := by
  obtain ⟨φ,hφ,f,F,hi,hg,ha,hF,hb,hn⟩ := D.limit_family hc h p d hcont
  rw [← Fintype.card_fin (Module.finrank ℂ (growthSpace A p d))]
  refine ball_mean_family_bound hi (fun l => ⟨1,zero_le_one,by simpa using hb l⟩) ?_ ?_
  · intro l
    exact hm φ hφ (f l) (fun i => growth_mono (by omega) (hg l i))
      (hn l) (F l) (hF l) (ha l)
  · intro l m
    refine hm φ hφ (fun i => f l i * f m i)
      (fun i => growth_mul (hg l i) (hg m i)) ?_ _ ((hF l).mul (hF m))
      ((ha l).mul₀ (ha m) (hF l) (hF m))
    intro i y hy
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_one₀ (hn l i y hy) (norm_nonneg _) (hn m i y hy)

/-- A single stable Euclidean blow-down of dimension below 2n rules out
the large holomorphic function space in Theorem 1.8. -/
theorem collapsed_dimension_bound [ProperSpace X] {n : ℕ} [ChartedSpace (Fin n → ℂ) X]
    (D : BlowDown X (0 : EuclideanSpace ℝ (Fin k))) (hk : k < 2*n)
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hm : D.MeanStable (holomorphicAlgebra n) p (2*d)) :
    Module.finrank ℂ (O n p d) ≤ N₃ n d := by
  refine (D.dimension_bound hc h (fun _ hg => MDifferentiable.continuous hg) hm).trans ?_
  exact Nat.choose_le_choose d (by omega)

end BlowDown
end KahlerRigidity.CheegerColding
