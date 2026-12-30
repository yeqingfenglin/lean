import KahlerRigidity.CheegerColding.ComplexDirections
import KahlerRigidity.CheegerColding.FiniteGrowth
import KahlerRigidity.CheegerColding.Rigidity
import KahlerRigidity.CoverMetric

/-!
# The Cheeger–Colding argument for holomorphic dimension rigidity

For a measured Euclidean blow-down, the theorem below gives the common
polynomial family needed from Lemma 4.1, with pairwise gradient identities.
The real Jacobian argument replaces the partial complex structure when
proving Theorems 1.8 and 1.9. See CheegerColding.md for the assumptions.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open MeasureTheory Metric MvPolynomial Filter

variable {X : Type*} [MetricSpace X] {n d k : ℕ} {p : X}

/-- The minimizing segments used for the covering argument also suffice
for constructing a line in a tangent of a nontrivial residual factor. -/
theorem segments_of_cover_segments (h : KahlerRigidity.HasSegments X) : HasSegments X := by
  intro x y
  obtain ⟨γ,hx,hy,hγ⟩ := h x y
  have ordered (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
      dist (γ s) (γ t) = dist s t * dist x y := by
    refine le_antisymm (by rw [Real.dist_eq,mul_comm]; exact hγ _ _) ?_
    have h₁ := hγ 0 s
    have h₂ := hγ t 1
    rw [hx,zero_sub,abs_neg,abs_of_nonneg hs] at h₁
    rw [hy,abs_of_nonpos (sub_nonpos.mpr ht)] at h₂
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [h₁,h₂,dist_triangle4 x (γ s) (γ t) y]
  refine ⟨γ,hx,hy,fun s hs t ht => ?_⟩
  rcases le_total s t with hst|hst
  · exact ordered s t hs.1 ht.2 hst
  · rw [dist_comm,dist_comm s]
    exact ordered t s ht.1 hs.2 hst

variable [ProperSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Finite dimensionality of the original holomorphic growth space. -/
theorem finite_O (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n)) (p : X) (d : ℕ) :
    FiniteDimensional ℂ (O n p d) :=
  finite_growth hc h (fun _ hg => MDifferentiable.continuous hg) p d

/-- The real-coordinate conclusion of Lemma 4.1 for varying subspaces
on rescalings of a fixed source. Products use the same subsequence. -/
theorem varying_limit_polynomials {r : ℕ}
    (D : BlowDown X (0 : Flat k))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hm : D.MeanStable (holomorphicAlgebra n) p (2*d))
    (V : ℕ → Submodule ℂ (X → ℂ)) (hV : ∀ i, V i ≤ O n p d)
    (hr : ∀ i, r ≤ Module.finrank ℂ (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin r → ℕ → X → ℂ)
        (P : Fin r → MvPolynomial (Fin k) ℂ),
        LinearIndependent ℂ P ∧ (∀ j i, f j i ∈ V (φ i)) ∧
        (∀ j, (P j).totalDegree ≤ d) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (D.sample (φ i) z))
          (fun z => realEval z (P j)) atTop) ∧
        (∀ j, BallMeanValue (fun z => realEval z (P j))) ∧
        (∀ j l, BallMeanValue (fun z => realEval z (P j * P l))) ∧
        (∀ j l, ∑ i, pderiv i (P j) * pderiv i (P l) = 0) ∧
        (∀ j i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f j i y‖ ≤ 1) := by
  obtain ⟨φ,hφ,f,F,hi,hmem,ha,hF,hb,hn⟩ := D.varying_limit_family hc h p d
    (fun _ hhol => MDifferentiable.continuous hhol) V hV hr
  have hg (j : Fin r) (i : ℕ) : f j i ∈ growthSpace (holomorphicAlgebra n) p d :=
    hV (φ i) (hmem j i)
  have h₁ (j) := hm φ hφ (f j) (fun i => growth_mono (by omega) (hg j i))
    (hn j) (F j) (hF j) (ha j)
  have h₂ (j l) : BallMeanValue (F j * F l) := by
    refine hm φ hφ (fun i => f j i * f l i)
      (fun i => growth_mul (hg j i) (hg l i)) ?_ _ ((hF j).mul (hF l))
      ((ha j).mul₀ (ha l) (hF j) (hF l))
    intro i y hy
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_one₀ (hn j i y hy) (norm_nonneg _) (hn l i y hy)
  choose P hd he using fun j => (h₁ j).polynomial (d := d)
    ⟨1,zero_le_one,by simpa using hb j⟩
  have he' (l) (x : EuclideanSpace ℝ (Fin k)) : realEval x (P l) = F l x := he l x
  refine ⟨φ,hφ,f,P,?_,hmem,hd,?_,?_,?_,fun j l =>
    orthogonal_of_ball_means (he' j) (he' l) (h₁ j) (h₁ l) (h₂ j l),hn⟩
  · apply linearIndependent_iff'.mpr
    intro s a hs l hl
    apply linearIndependent_iff'.mp hi s a _ l hl
    funext x
    have hv := congrArg (realEval x) hs
    simpa only [map_sum,map_smul,he',map_zero,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hv
  · intro j
    simp_rw [he']
    exact ha j
  · intro j
    simp_rw [he']
    exact h₁ j
  · intro j l
    simp_rw [map_mul,he']
    exact h₂ j l

/-- Real-coordinate form of the part of Lemma 4.1 needed here. The family
has the entire source dimension, converges on a common subsequence, and
has ball means for every pairwise product. In particular, squaring takes
place on the same model. -/
theorem normalized_limit_polynomials
    (D : BlowDown X (0 : Flat k))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hm : D.MeanStable (holomorphicAlgebra n) p (2*d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin (Module.finrank ℂ (O n p d)) → ℕ → X → ℂ)
        (P : Fin (Module.finrank ℂ (O n p d)) → MvPolynomial (Fin k) ℂ),
        LinearIndependent ℂ P ∧ (∀ j i, f j i ∈ O n p d) ∧
        (∀ j, (P j).totalDegree ≤ d) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (D.sample (φ i) z))
          (fun z => realEval z (P j)) atTop) ∧
        (∀ j, BallMeanValue (fun z => realEval z (P j))) ∧
        (∀ j l, BallMeanValue (fun z => realEval z (P j * P l))) ∧
        (∀ j l, ∑ i, pderiv i (P j) * pderiv i (P l) = 0) ∧
        (∀ j i y, dist (D.center (φ i)) y ≤ D.scale (φ i) → ‖f j i y‖ ≤ 1) :=
  varying_limit_polynomials D hc h hm (fun _ => O n p d)
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- The limit family without the normalization field. -/
theorem holomorphic_limit_polynomials
    (D : BlowDown X (0 : Flat k))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hm : D.MeanStable (holomorphicAlgebra n) p (2*d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (f : Fin (Module.finrank ℂ (O n p d)) → ℕ → X → ℂ)
        (P : Fin (Module.finrank ℂ (O n p d)) → MvPolynomial (Fin k) ℂ),
        LinearIndependent ℂ P ∧ (∀ j i, f j i ∈ O n p d) ∧
        (∀ j, (P j).totalDegree ≤ d) ∧
        (∀ j, TendstoLocallyUniformly (fun i z => f j i (D.sample (φ i) z))
          (fun z => realEval z (P j)) atTop) ∧
        (∀ j, BallMeanValue (fun z => realEval z (P j))) ∧
        (∀ j l, BallMeanValue (fun z => realEval z (P j * P l))) ∧
        (∀ j l, ∑ i, pderiv i (P j) * pderiv i (P l) = 0) := by
  obtain ⟨φ,hφ,f,P,hi,hg,hd,ha,h₁,h₂,ho,_⟩ := normalized_limit_polynomials D hc h hm
  exact ⟨φ,hφ,f,P,hi,hg,hd,ha,h₁,h₂,ho⟩

end KahlerRigidity.CheegerColding
