import KahlerRigidity.LocalPSHChart
import KahlerRigidity.EnvelopeHessian
import PoincareLib.Geometry.Riemannian.Comparison.Volume.Conjugate.Realization.Junction
import PshLines.LeviForm

/-!
# The plane trace in complex coordinates

Second derivatives of a chart along geodesics drop out of the complex
trace. Applying the real chain rule first to an arbitrary smooth function
and then to its linearization exhibits the cancellation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "J₀" => 𝓘(ℝ, Fin n → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin n → ℂ)
local notation "TX" => TangentSpace (𝓡 m)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open ParallelTranslation

open PshLines

private theorem chart_chain_rule {q : ℝ → E}
    (hq : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ q t) {F : E → ℝ} (hF : ContDiff ℝ ∞ F) :
    deriv (deriv (F ∘ q)) 0 = realHessian F (q 0) (deriv q 0) (deriv q 0) +
      fderiv ℝ F (q 0) (deriv (deriv q) 0) := by
  have hq' := (hq.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have hq'' := ((hq.self_of_nhds.derivWithin (m:=1) (WithTop.coe_le_coe.mpr
    (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))).differentiableAt
    (by simp)).hasDerivAt
  have hF' := ((hF.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr
    (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))).differentiable
    (by simp) (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq'
  rw [realHessian_eq_fderiv]
  apply HasDerivAt.deriv
  apply (hF'.clm_apply hq'').congr_of_eventuallyEq
  filter_upwards [hq] with t ht
  exact (((hF.differentiable (by simp) (q t)).hasFDerivAt).comp_hasDerivAt t
    (ht.differentiableAt (by simp)).hasDerivAt).deriv

variable {c : OpenPartialHomeomorph X (Fin n → ℂ)} {y : X}

private theorem chart_hessian (ha : K.AtlasCompatible n)
    (hc : c ∈ atlas E X) (hy : y ∈ c.source) (v : TX y) :
    ∃ a : E, ∀ F : E → ℝ, ContDiff ℝ ∞ F →
      D.hessian (F ∘ c) y v v =
        realHessian F (c y) (mvfderiv Iᵣ c y v) (mvfderiv Iᵣ c y v) + fderiv ℝ F (c y) a := by
  obtain ⟨δ,hδ,_,γ,hγ,hγ0,hγv⟩ := g.exists_geodesic_initial_data y v
  have ht : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ,hδ⟩
  have h0 : γ 0 ∈ c.source := by rwa [hγ0]
  have hs (z : X) (hz : z ∈ c.source) := (K.localChart_differential ha hc hz).1
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (c ∘ γ) t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,
      (hγ.contMDiffAt ht).continuousAt.preimage_mem_nhds
        (c.open_source.mem_nhds h0)] with t h ht'
    exact contMDiffAt_iff_contDiffAt.mp ((hs (γ t) ht').comp t
      (Conjugate.Realization.contMDiffAt_of_isGeodesicOn hγ h))
  have hd := (hγ.contMDiffAt ht).mdifferentiableAt (by simp)
  have hvel : mfderiv R Iᵣ γ 0 1 = (show EuclideanSpace ℝ (Fin m) from v) :=
    (Envelope.deriv_chart_eq_velocity hd hγ0).symm.trans hγv.deriv
  have hqv : deriv (c ∘ γ) 0 = mvfderiv Iᵣ c y v := by
    have hh := congrArg (fun L => L (1:ℝ))
      (mfderiv_comp 0 ((hs _ h0).mdifferentiableAt (by simp)) hd)
    rw [mfderiv_eq_fderiv] at hh
    change (fderiv ℝ (c ∘ γ) 0) (1:ℝ) =
      mfderiv Iᵣ J₀ c (γ 0) (mfderiv R Iᵣ γ 0 1) at hh
    rw [fderiv_eq_smul_deriv,one_smul,hvel,hγ0] at hh
    exact hh
  refine ⟨deriv (deriv (c ∘ γ)) 0,fun F hF => ?_⟩
  have hFc : ContMDiffOn Iᵣ R ∞ (F ∘ c) c.source :=
    fun z hz => (hF.contMDiff.contMDiffAt.comp z (hs z hz)).contMDiffWithinAt
  have hh := (D.hasDerivAt_deriv_comp_geodesic_of_contMDiffOn c.open_source hFc hγ ht h0).deriv
  rw [hvel,hγ0] at hh
  rw [← hh,Function.comp_assoc,chart_chain_rule hq hF,hqv,Function.comp_apply,hγ0]

theorem planeTrace_coordinates (ha : K.AtlasCompatible n)
    (hc : c ∈ atlas E X) (hy : y ∈ c.source)
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (v : TX y) :
    K.planeTrace (F ∘ c) y v = 4 * leviForm F (c y) (mvfderiv Iᵣ c y v) := by
  obtain ⟨a,ha'⟩ := K.chart_hessian ha hc hy v
  obtain ⟨b,hb'⟩ := K.chart_hessian ha hc hy (K.J y v)
  let L := fderiv ℝ F (c y)
  have hzero := K.localChart_linear ha hc hy L v
  have hlin (w : E) : realHessian L (c y) w w = 0 := by
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    simp [realHessian_eq_fderiv,he]
  rw [planeTrace,ha' L L.contDiff,hb' L L.contDiff,hlin,hlin,ContinuousLinearMap.fderiv,
    zero_add,zero_add] at hzero
  rw [planeTrace,ha' F hF,hb' F hF,(K.localChart_differential ha hc hy).2 v]
  unfold leviForm
  dsimp [L] at hzero
  linarith only [hzero]

end KahlerRigidity.Liu.ParallelComplexStructure
