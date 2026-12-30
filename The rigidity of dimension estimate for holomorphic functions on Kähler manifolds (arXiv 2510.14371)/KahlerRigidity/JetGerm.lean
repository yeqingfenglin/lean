import KahlerRigidity.Manifold
import KahlerRigidity.LiuAtlas
import KahlerRigidity.UniformWeightSquare

/-!
# Holomorphic germs and the support of the antiholomorphic derivative
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight


variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


local notation "IC" => 𝓘(ℝ, ℂ)
local notation "JC" => 𝓘(ℂ, ℂ)

variable {f : X → ℂ} {q : X}

theorem off_dbar_support (ha : K.AtlasCompatible n)
    (hf : ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC f z) :
    q ∉ tsupport (dbar K (fun y => (f y).re) (fun y => (f y).im)) := by
  obtain ⟨U,hU,ho,hq⟩ := _root_.mem_nhds_iff.mp hf
  obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha ho
    (f := f) (fun z hz => (hU hz).mdifferentiableWithinAt)
  have hcr := K.isCR_of_mvfderiv_on ho hs hl
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [ho.eventually_mem hq] with z hz
  change D.gradient (fun y => (f y).re) z +
    K.J z (D.gradient (fun y => (f y).im) z) = 0
  rw [K.gradient_im_at (hcr z hz),K.sq,add_neg_cancel]

theorem harmonic_on (ha : K.AtlasCompatible n) {U : Set X} (ho : IsOpen U)
    (hf : MDifferentiableOn Iₙ JC f U) {z : X} (hz : z ∈ U) :
    D.laplacian (fun y => (f y).re) z = 0 ∧ D.laplacian (fun y => (f y).im) z = 0 := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear_on ha ho hf
  obtain ⟨hu,hv⟩ := smooth_parts_on hs
  have hh := K.hessian_pair_on ho hu hv (K.isCR_of_mvfderiv_on ho hs hl) hz
  exact ⟨K.laplacian_zero_of_pair (hu.contMDiffAt (ho.mem_nhds hz)) (fun w => (hh w).1),
    K.laplacian_zero_of_pair (hv.contMDiffAt (ho.mem_nhds hz)) (fun w => (hh w).2)⟩

theorem harmonic_difference (ha : K.AtlasCompatible n)
    (hf : ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC f z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ H ∈ holomorphicAlgebra n (X := X), ∀ z : X, dist q z < 4*r →
      D.laplacian (fun y => ((H-f) y).re) z = 0 ∧
        D.laplacian (fun y => ((H-f) y).im) z = 0 := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < δ/4))] with r hr
  intro H hH z hz
  have hh' : MDifferentiableOn Iₙ JC f (ball q δ) :=
    fun y hy => (hh hy).mdifferentiableWithinAt
  have hH' : MDifferentiable Iₙ JC H := hH
  exact harmonic_on K ha isOpen_ball (hH'.mdifferentiableOn.sub hh')
    (by rw [mem_ball,dist_comm]; change r < δ/4 at hr; linarith)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
