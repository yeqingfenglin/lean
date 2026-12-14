import KahlerRigidity.CheegerColding.ContractionIntegral
import KahlerRigidity.CheegerColding.Midpoint
import KahlerRigidity.CheegerColding.Splitting
import KahlerRigidity.CheegerColding.WeakStability
import KahlerRigidity.CheegerColding.WeakVolume

/-!
# Cheeger–Colding inputs for the second rigidity threshold

The metric alternatives are a regular point in a limit at infinity, or
one-line splitting for residual factors of such limits. All other uses
of Euclideanity are local to a single collapsed sequence. No theorem here
postulates a dimension-preserving family of polynomials or the dimension
drop of the metric limit.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {p : X} {n d : ℕ}

/-- Vanishing of the original, unrenormalized volume ratios. -/
def Collapsing {k : ℕ} (D : BlowDown X (0 : Flat k)) (μ : Measure X) (n : ℕ) : Prop :=
  Tendsto (fun i => volumeRatio μ n (D.center i) (D.scale i)) atTop (𝓝 0)

/-- The part of the Cheeger–Colding argument before any functions are chosen.
The two options for producing a Euclidean model are independent proofs. -/
theorem collapsed_euclidean (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hmodel : HasRegularPointAtInfinity p ∨ (HasSegments X ∧ SplitsResidualLines p))
    (hfull : EuclideanVolumeLower μ n (0 : Flat (2*n)))
    (hneg : ¬MaximalVolumeGrowth μ n) :
    ∃ k : ℕ, k < 2*n ∧ ∃ D : BlowDown X (0 : Flat k), Collapsing D μ n := by
  have hex : ∃ k : ℕ, MovingLimit p (0 : Flat k) := by
    rcases hmodel with h|⟨hs,hl⟩
    · exact euclidean_of_regular_point p bg hf hpos h
    · exact euclidean_of_splitting p bg hf hpos hs hl
  obtain ⟨k,hk⟩ := hex
  obtain ⟨D,hD⟩ := hk.collapsed (bg _) (hf _) hneg
  refine ⟨k,lt_of_le_of_ne (D.dimension_le bg hf hpos) ?_,D,hD⟩
  intro he
  subst k
  obtain ⟨R,ε,c,hR,hε,hc,hv⟩ := hfull
  obtain ⟨i,hi,hlt⟩ := ((D.approx R hR ε hε).and (hD.eventually (gt_mem_nhds hc))).exists
  exact hlt.not_ge (hv _ _ (D.pos i) hi)

variable [ProperSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- A local version: assuming failure of maximal volume growth, the dimension
threshold excludes even one stable Euclidean blow-down below dimension 2n. -/
theorem volume_growth_of_scalar_stability
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hmodel : HasRegularPointAtInfinity p ∨ (HasSegments X ∧ SplitsResidualLines p))
    (hfull : EuclideanVolumeLower μ n (0 : Flat (2*n)))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hs : ∀ k < 2*n, ∀ D : BlowDown X (0 : Flat k), Collapsing D μ n →
      D.MeanStable (holomorphicAlgebra n) p (2*d))
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n := by
  by_contra hneg
  obtain ⟨k,hk,D,hD⟩ := collapsed_euclidean bg hf hpos hmodel hfull hneg
  exact (Nat.not_succ_le_self _) (hdim.trans
    (D.collapsed_dimension_bound hk hc h (hs k hk D hD)))

/-- Theorem 1.8 with separate volume and scalar analytic inputs. One may
supply either compactly supported Laplacian tests or a source mean defect
at order 2d. Both are stated before choosing the limiting family. -/
theorem volume_growth_of_cheeger_colding
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hmodel : HasRegularPointAtInfinity p ∨ (HasSegments X ∧ SplitsResidualLines p))
    (hfull : EuclideanVolumeLower μ n (0 : Flat (2*n)))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hw : ∀ k < 2*n, ∀ D : BlowDown X (0 : Flat k), Collapsing D μ n →
      D.WeakVolume μ D.coordinates)
    (ht : ∀ k, ∀ hk : k < 2*n, ∀ D : BlowDown X (0 : Flat k), ∀ hD : Collapsing D μ n,
      (D.measuredData hf (hw k hk D hD)).LaplaceTests (holomorphicAlgebra n) ∨
      D.MeanDefect μ (holomorphicAlgebra n) p (2*d))
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n := by
  refine volume_growth_of_scalar_stability bg hf hpos hmodel hfull hc h ?_ hdim
  intro k hk D hD
  let M := D.measuredData hf (hw k hk D hD)
  have hcont : ∀ f ∈ holomorphicAlgebra n (X := X), Continuous f :=
    fun _ hg => MDifferentiable.continuous hg
  rcases ht k hk D hD with htest|hmean
  · exact M.stable_of_tests hf hc h hcont htest p (2*d)
  · exact M.stable hf hc h hcont hmean

/-- Theorem 1.9, retaining the independent uniformization implication. -/
theorem second_rigidity_of_cheeger_colding
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hmodel : HasRegularPointAtInfinity p ∨ (HasSegments X ∧ SplitsResidualLines p))
    (hfull : EuclideanVolumeLower μ n (0 : Flat (2*n)))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (hw : ∀ k < 2*n, ∀ D : BlowDown X (0 : Flat k), Collapsing D μ n →
      D.WeakVolume μ D.coordinates)
    (ht : ∀ k, ∀ hk : k < 2*n, ∀ D : BlowDown X (0 : Flat k), ∀ hD : Collapsing D μ n,
      (D.measuredData hf (hw k hk D hD)).LaplaceTests (holomorphicAlgebra n) ∨
      D.MeanDefect μ (holomorphicAlgebra n) p (2*d))
    (uniformization : MaximalVolumeGrowth μ n → BiholomorphicToSpace n X)
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n ∧ BiholomorphicToSpace n X := by
  have hg := volume_growth_of_cheeger_colding bg hf hpos hmodel hfull hc h hw ht hdim
  exact ⟨hg,uniformization hg⟩

/-- A single source transport condition supplies Bishop–Gromov, all the
minimizing segments, and normalized weak volume convergence. The
full-dimensional volume estimate still concerns the unnormalized measure. -/
theorem volume_growth_of_measure_contraction
    (hm : MeasureContraction μ n)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (hmodel : HasRegularPointAtInfinity p ∨ SplitsResidualLines p)
    (hfull : EuclideanVolumeLower μ n (0 : Flat (2*n)))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (h : ∀ x : X, ThreeCircle x (holomorphicAlgebra n))
    (ht : ∀ k, ∀ _ : k < 2*n, ∀ D : BlowDown X (0 : Flat k), Collapsing D μ n →
      (D.measuredData hf (D.weakVolume_of_contraction hm hf hpos)).LaplaceTests
          (holomorphicAlgebra n) ∨ D.MeanDefect μ (holomorphicAlgebra n) p (2*d))
    (hdim : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth μ n := by
  have hs : HasSegments X :=
    segments_of_approximate_midpoints (hm.approximate_midpoints hpos)
  exact volume_growth_of_cheeger_colding (hm.bishopGromov hf) hf hpos
    (hmodel.imp_right (fun hl => ⟨hs,hl⟩)) hfull hc h
    (fun _ _ D _ => D.weakVolume_of_contraction hm hf hpos) ht hdim

end KahlerRigidity.CheegerColding
