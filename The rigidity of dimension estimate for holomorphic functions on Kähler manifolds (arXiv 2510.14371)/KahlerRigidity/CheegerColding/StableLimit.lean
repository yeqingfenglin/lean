import KahlerRigidity.CheegerColding.LimitComparison
import KahlerRigidity.CheegerColding.HarmonicComparison
import KahlerRigidity.CheegerColding.SphereApprox
import KahlerRigidity.CheegerColding.ApproximateHarmonic
import KahlerRigidity.LiuCheegerColding

/-!
# Mean stability of holomorphic functions on Euclidean blow-downs

Real projections of the limit satisfy quadratic comparison. Approximating
the boundary data by harmonic functions and comparing with both signs
gives uniform harmonic approximation throughout each closed ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MeasureTheory Metric Laplacian InnerProductSpace
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

theorem distributional_of_quadratic {k : ℕ}
    (F : EuclideanSpace ℝ (Fin k) → ℂ) (hF : Continuous F)
    (h : ∀ l : ℂ →L[ℝ] ℝ, QuadraticComparison (l ∘ F)) : DistributionalHarmonic F := by
  apply distributional_of_approximation F hF
  intro l R hR ε hε
  by_cases hk : k = 0
  · subst k
    refine ⟨fun _ => l (F 0),contDiff_const,fun z => by rw [laplacian_const]; rfl,?_⟩
    intro z _
    simpa [Subsingleton.elim z 0] using hε.le
  have hu := l.continuous.comp hF
  obtain ⟨f,hf,hΔ,hs⟩ := sphere_approx 0 R hR _ hu ε hε
  refine ⟨f,hf,hΔ,fun z hz => abs_le.mpr ⟨?_,?_⟩⟩
  · have hn : ∀ x, Δ (-f) x = 0 := fun x => by simp [laplacian_neg,hΔ]
    have hm := (h (-l)).boundary (Nat.pos_of_ne_zero hk) ((-l).continuous.comp hF)
      (-f) hf.neg hn hR (by
        intro x hx
        simp only [Function.comp_apply,neg_apply,Pi.neg_apply]
        have hh := (abs_lt.mp (hs x hx)).1
        simp only [Function.comp_apply] at hh
        linarith) z hz
    simp only [Function.comp_apply,neg_apply,Pi.neg_apply] at hm
    linarith
  · exact (h l).boundary (Nat.pos_of_ne_zero hk) hu f hf hΔ hR
      (fun x hx => (abs_lt.mp (hs x hx)).2.le) z hz

end KahlerRigidity.CheegerColding

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n k d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- This conclusion holds for every Euclidean blow-down, in every growth order. -/
theorem mean_stable (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : Flat k)) (p : X) (j : ℕ) :
    B.MeanStable (holomorphicAlgebra n) p j := by
  intro φ hφ f hg hn F hF hu
  exact (distributional_of_quadratic F hF
    (K.limit_quadratic ha hm hdim hc hd hb B hφ hg hn hF hu)).ballMean

/-- The sharp real-dimensional estimate at any Euclidean blow-down. -/
theorem euclidean_dimension (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (B : BlowDown X (0 : Flat k)) (p : X) (d : ℕ) :
    Module.finrank ℂ (O n p d) ≤ N₁ (k/2) d := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  exact B.dimension_bound hg ht (fun _ hf => MDifferentiable.continuous hf)
    (K.mean_stable ha hm hdim hc hd hb B p (2*d))

/-- Only the geometric existence of Euclidean directions and the absolute
volume lower bound are used in addition to the Kähler assumptions. -/
theorem volume_growth_of_metric_inputs {p : X}
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hmodel : HasRegularPointAtInfinity p ∨ SplitsResidualLines p)
    (hfull : EuclideanVolumeLower g.volumeMeasure n (0 : Flat (2*n)))
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    MaximalVolumeGrowth g.volumeMeasure n := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  have hmc := measureContraction_of_ricci D (Nat.succ_pos _) hdim hc hd (K.ricci_nonneg hb)
  have hf := volume_ball_ne_top hc hd
  exact volume_growth_of_scalar_stability (hmc.bishopGromov hf) hf (volume_ball_pos (g := g))
    (hmodel.imp_right (fun hl => ⟨hasSegments_of_complete hc hd,hl⟩)) hfull hg ht
    (fun _ _ B _ => K.mean_stable ha hm hdim hc hd hb B p (2*d)) hsize

end KahlerRigidity.Liu.ParallelComplexStructure
