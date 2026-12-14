import KahlerRigidity.CheegerColding
import KahlerRigidity.CheegerColding.SeparatedImage
import KahlerRigidity.CheegerColding.LimitRank

/-!
# Separating a small sphere by polynomial-growth functions

Choose the full-rank minor of the limiting polynomial family and keep
the normalized source functions that produce those coordinates. The
uniform convergence on moving balls transfers boundary separation.
-/

noncomputable section
set_option autoImplicit false
namespace KahlerRigidity.CheegerColding.BlowDown
open Metric Filter MeasureTheory
open scoped Topology

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ProperSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ChartedSpace (Fin n → ℂ) X]
  {p : X} {μ : Measure X}

/-- Boundary separation in the full-dimensional case, before any
perturbation on the source. -/
theorem separating_family (B : BlowDown X (0 : Flat (2*n)))
    (hc : UniformGradient (holomorphicAlgebra n (X := X)))
    (ht : ∀ y : X, ThreeCircle y (holomorphicAlgebra n))
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤)
    (hw : B.WeakVolume μ B.coordinates)
    (hm : B.MeanStable (holomorphicAlgebra n) p (2*d))
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ (φ : ℕ → ℕ) (x : Flat (2*n)) (R δ : ℝ) (a : Fin n → ℂ)
      (f : ℕ → X → Fin n → ℂ), StrictMono φ ∧ 0 < R ∧ 0 < δ ∧
      (∀ i j, (fun y => f i y j) ∈ O n p d) ∧
      (∀ i j y, dist (B.center (φ i)) y ≤ B.scale (φ i) → ‖f i y j‖ ≤ 1) ∧
      ∀ᶠ i in atTop, dist (f i (B.sample (φ i) x)) a < δ/4 ∧
        ∀ y ∈ sphere (B.sample (φ i) x) (B.scale (φ i)*R), 3*δ ≤ dist (f i y) a := by
  obtain ⟨φ,hφ,f,P,hi,hg,hd,ha,hmean,_,ho,hn⟩ := normalized_limit_polynomials B hc ht hm
  obtain ⟨e,x,R,hR,hinj⟩ := limit_rank hi hd ho (by rwa [Fintype.card_fin])
  let G := fun (z : Flat (2*n)) j => realEval z (P (e j))
  let g := fun i y j => f (e j) i y
  have hG : Continuous G := continuous_pi fun j => (hmean (e j)).1
  let W := B.measuredData hf hw
  have hu (L : ℝ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ∀ y ∈ B.sourceBall (φ i) 0 L,
        dist (g i y) (G (B.coordinates (φ i) y)) < ε := by
    have hs (j : Fin n) := W.uniform_on_ball hc ht hφ (hg (e j)) (hn (e j))
      (ha (e j)) 0 L hL (ε/2) (half_pos hε)
    filter_upwards [eventually_all.mpr hs] with i h
    intro y hy
    exact ((dist_pi_le_iff (half_pos hε).le).mpr
      (fun j => (h j y hy).2.le)).trans_lt (half_lt_self hε)
  obtain ⟨δ,hδ,hs⟩ := B.image_separation hφ hG hR hinj hu
  have hlim : Tendsto (fun i => g i (B.sample (φ i) x)) atTop (𝓝 (G x)) :=
    tendsto_pi_nhds.mpr (fun j =>
      (tendstoLocallyUniformlyOn_univ.mpr (ha (e j))).tendsto_at (Set.mem_univ x))
  exact ⟨φ,x,R/2,δ,G x,g,hφ,half_pos hR,hδ,fun i j => hg (e j) i,
    fun i j => hn (e j) i,(hlim.eventually (ball_mem_nhds _ (by positivity : 0 < δ/4))).and hs⟩

end KahlerRigidity.CheegerColding.BlowDown
