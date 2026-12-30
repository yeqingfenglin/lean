import KahlerRigidity.RealInverse
import KahlerRigidity.ExtremalSplitJets
import KahlerRigidity.LiuCoordinates
import PoincareLib.Geometry.Riemannian.Tensor.LocalCalculus

/-!
# Smooth real coordinate fields for the centered holomorphic chart

The fields are the pullbacks of constant vectors. In matching real and
complex dimensions invertibility follows from atlas compatibility by the
inverse chart theorem. It is not a separate regularity input.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

open Set Filter PoincareMT VectorField
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "IR" => (𝓡 m)
local notation "EE" => (Fin n → ℂ)
local notation "IE" => 𝓘(ℝ, EE)
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y

/-- Differential of the centered parametrization and the corresponding
smooth coordinate fields on the manifold. -/
theorem centered_chart_fields (ha : K.AtlasCompatible n) (hdim : m = 2*n)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (p : X) :
    let ψ := (K.coordinates ha hd p).param
    ContMDiffAt IE IR ∞ ψ 0 ∧
    ∃ Z : EE → TM, (∀ v, SmoothField (Z v) p) ∧
      Function.Surjective (fun v => Z v p) ∧
      ∀ᶠ z in 𝓝 (0 : EE), MDifferentiableAt IE IR ψ z ∧
        ∀ v : EE, mfderiv IE IR ψ z v = Z v (ψ z) := by
  intro ψ
  let c := chartAt EE p
  let τ : EE → EE := fun z => c p + z
  have hp : p ∈ c.source := mem_chart_source _ _
  have hc {x : X} (hx : x ∈ c.source) : ContMDiffAt IR IE ∞ c x :=
    K.contMDiffAt_chart_of_holomorphic ha c (mdifferentiable_chart (I:=𝓘(ℂ,EE)) p).1 hx
  have hi {x : X} (hx : x ∈ c.source) : (mfderiv IR IE c x).IsInvertible := by
    have hb := K.bijective_chartAt_mvfderiv ha hdim p hx
    let _ : FiniteDimensional ℝ (TangentSpace IR x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin m)))
    exact ⟨(LinearEquiv.ofBijective (mvfderiv IR c x).toLinearMap hb).toContinuousLinearEquiv,rfl⟩
  let Z : EE → TM := fun v => mpullback IR IE c (fun _ => v)
  have hZ (v : EE) : SmoothField (Z v) p := by
    filter_upwards [c.open_source.mem_nhds hp] with y hy
    have hv : ContMDiffAt IE ((IE).prod IE) ∞
        (fun z : EE => Bundle.TotalSpace.mk' EE z (E := TangentSpace IE) v) (c y) := by
      rw [Bundle.contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
    exact hv.mpullback_vectorField_preimage (hc hy) (hi hy) (by simp)
  have hτ : ContMDiff IE IE ∞ τ := (contDiff_const.add contDiff_id).contMDiff
  have hψ {z : EE} (hz : τ z ∈ c.target) : ContMDiffAt IE IR ∞ ψ z :=
    ((K.contMDiffOn_chartAt_symm ha hdim p).contMDiffAt
      (c.open_target.mem_nhds hz)).comp z (hτ z)
  have h₀ : τ 0 ∈ c.target := by simpa [τ] using c.map_source hp
  refine ⟨hψ h₀,Z,hZ,fun a => ⟨mvfderiv IR c p a, (hi hp).inverse_apply_self a⟩,?_⟩
  have ht : ∀ᶠ z in 𝓝 (0 : EE), τ z ∈ c.target :=
    hτ.continuous.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds h₀)
  filter_upwards [eventually_eventually_nhds.mpr ht] with z hz
  have hψ' := (hψ hz.self_of_nhds).mdifferentiableAt (by simp)
  have hy : ψ z ∈ c.source := c.map_target hz.self_of_nhds
  refine ⟨hψ',fun v => ?_⟩
  apply (hi hy).injective
  have he : c ∘ ψ =ᶠ[𝓝 z] τ := hz.mono fun _ hw => c.right_inv hw
  have he' := he.mfderiv_eq (I := IE) (I' := IE)
  rw [mfderiv_comp z ((hc hy).mdifferentiableAt (by simp)) hψ',mfderiv_eq_fderiv] at he'
  have hder : fderiv ℝ τ z = ContinuousLinearMap.id ℝ EE :=
    ((hasFDerivAt_id z).const_add (c p)).fderiv
  rw [← ContinuousLinearMap.comp_apply,he',hder]
  exact ((hi hy).self_apply_inverse v).symm

end KahlerRigidity.Liu.ParallelComplexStructure
