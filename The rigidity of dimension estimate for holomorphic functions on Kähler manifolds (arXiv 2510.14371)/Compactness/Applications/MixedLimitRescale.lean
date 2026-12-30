import CheegerColding.ScaledRicci
import CheegerColding.BlowDownPointed
import Applications.MixedLimitCR
import Applications.MixedLimitApproximation

/-!
# Rescaling a fixed source with parallel complex structure

The topology, connection and almost complex tensor are unchanged
when the metric is multiplied by a constant. This identifies the
intrinsic differential equations used for the harmonic frames.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

universe u

variable {m n k : ℕ} {X : Type u} [MetricSpace X]
    (M : RicciModel m 0 X)
    (J : letI := M.charts
         letI := M.smooth
         ParallelComplexStructure M.D)
    (r : Ioi (0 : ℝ))

private def setZero {t : ℝ} (N : RicciModel m t X) (ht : t = 0) :
    RicciModel m 0 X := by
  refine @RicciModel.mk m 0 X _ N.connected N.charts N.smooth
    N.g N.D N.complete N.intrinsic le_rfl ?_
  intro x v
  simpa only [ht] using N.ricci x v

private def zeroRescale : @RicciModel m 0 X (M.scaledSpace r) :=
  @setZero m X (M.scaledSpace r) _ (M.rescale r) (zero_mul _)

private def scaledComplex :
    let N := zeroRescale M r
    letI := M.scaledSpace r
    letI := N.charts
    letI := N.smooth
    ParallelComplexStructure N.D := by
  letI := M.charts
  letI := M.smooth
  refine ⟨J.J,J.sq,?_,J.smooth,J.parallel⟩
  intro x v w
  exact congrArg (fun t : ℝ => (r.val⁻¹)^2*t) (J.isometry x v w)

private theorem rescaled_copy :
    ∃ (Y : Type u) (_ : MetricSpace Y) (N : RicciModel m 0 Y)
      (K : letI := N.charts
           letI := N.smooth
           ParallelComplexStructure N.D) (e : X ≃ Y),
        (∀ x y, dist (e x) (e y) = dist x y / r.val) ∧
        ∀ f : X → ℂ,
          (letI := M.charts
           letI := M.smooth
           SourceHolomorphic J f) →
          (letI := N.charts
           letI := N.smooth
           SourceHolomorphic K (f ∘ e.symm)) :=
  ⟨X,M.scaledSpace r,zeroRescale M r,scaledComplex M J r,Equiv.refl X,
    M.scaled_dist r,fun _ h => h⟩

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- A common compression without a lower bound on the dimension of the limit. -/
theorem fixed_source_compression (hm : 0 < m) (hdim : m+1 = 2*n)
    (B : BlowDown X (0 : E)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {A : Subalgebra ℂ (X → ℂ)}
    (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hs : ∀ f ∈ A, letI := M.charts
                   letI := M.smooth
                   SourceHolomorphic J f) :
    ∃ T : E →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n),
      ∀ (P : MvPolynomial (Fin k) ℂ) (f : ℕ → X → ℂ) (p : X) (d : ℕ),
        (∀ i, f i ∈ growthSpace A p d) →
        TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z))
          (fun z => realEval z P) atTop → LocalCR T P := by
  let _ := M.proper
  let s (i : ℕ) : Ioi (0:ℝ) := ⟨B.scale (φ i),B.pos _⟩
  let b (i : ℕ) := B.sample (φ i)
  have hb : _root_.CheegerColding.BlowDown.Approximates (0 : E) s b := by
    intro R hR δ hδ
    filter_upwards [hφ.tendsto_atTop.eventually (B.approx R hR δ hδ)] with i hi
    exact ⟨hi.distortion,hi.dense⟩
  choose Y dY N K e he hK using fun i => rescaled_copy M J (s i)
  let _ : ∀ i, MetricSpace (Y i) := dY
  let _ : ∀ i, MeasurableSpace (Y i) := fun i => borel (Y i)
  let _ : ∀ i, BorelSpace (Y i) := fun i => ⟨rfl⟩
  let L := hb.pointed e he
  let a := Classical.choice L.exists_borelInverse
  obtain ⟨T,hT⟩ := polynomial_compression a N K hm hdim
  refine ⟨T,fun P f p d hf ha => ?_⟩
  let _ := M.charts
  let _ := M.smooth
  have hhol (i) := hs (f i) (hf i).1
  apply hT P (fun i => f i ∘ (e i).symm) (fun i => hK i _ (hhol i))
  apply sampled_convergence a hg ht e (fun i => (s i).property) he hf
    (fun i => (hhol i).1.continuous) (continuous_realEval P)
  simpa only [L,_root_.CheegerColding.BlowDown.Approximates.pointed,b,
    Equiv.symm_apply_apply] using ha

theorem fixed_source (hm : 0 < m) (hdim : m+1 = 2*n)
    (hk : n+1 ≤ k) (hk' : k < 2*n)
    (B : BlowDown X (0 : E)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {A : Subalgebra ℂ (X → ℂ)}
    (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hs : ∀ f ∈ A, letI := M.charts
                   letI := M.smooth
                   SourceHolomorphic J f) :
    ∃ T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] E,
      ∀ (P : MvPolynomial (Fin k) ℂ) (f : ℕ → X → ℂ) (p : X) (d : ℕ),
        (∀ i, f i ∈ growthSpace A p d) →
        TendstoLocallyUniformly (fun i z => f i (B.sample (φ i) z))
          (fun z => realEval z P) atTop → EntireSlices T P ∧ HarmonicSlices T P := by
  obtain ⟨S,hS⟩ := fixed_source_compression M J hm hdim B φ hφ hg ht hs
  obtain ⟨T,hT⟩ := adapted_coordinates S hk hk'
  refine ⟨T,fun P f p d hf ha => ?_⟩
  have h := hS P f p d hf ha
  exact ⟨h.entire T hT,h.harmonic T hT⟩

end KahlerRigidity.CheegerColding.MixedLimit
