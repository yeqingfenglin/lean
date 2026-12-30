import KahlerRigidity.VectorBochnerBasic
import KahlerRigidity.UniformWeightAdjoint
import PoincareLib.Geometry.Riemannian.Tensor.MaximumPrinciple.DerivativeRegularity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

theorem dbar_smoothAt (hV : ContMDiffAt Iᵣ IT ∞ (T% V) x)
    (hA : ContMDiffAt Iᵣ IT ∞ (T% A) x) :
    ContMDiffAt Iᵣ IT ∞ (T% (fun y => dbar K V y (A y))) x :=
  (D.contMDiffAt_covariantDerivativeOnFields hA hV).add_section
    (K.smooth (D.covariantDerivativeOnFields (K.rotate A) V) x
      (D.contMDiffAt_covariantDerivativeOnFields (K.smooth A x hA) hV))

theorem dbar_reg (hV : SmoothField V x) (hA : SmoothField A x) :
    SmoothField (fun y => dbar K V y (A y)) x := by
  filter_upwards [hV,hA] with y hy hy'
  exact dbar_smoothAt K hy hy'

theorem dbar_zero (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hx : x ∉ tsupport V) :
    dbar K V x = 0 := by
  have h := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hV x).mdifferentiableAt (by simp)) (Bundle.mdifferentiableAt_zeroSection ..)
    (by simp) (notMem_tsupport_iff_eventuallyEq.mp hx)
  have h' := h.trans (D.connection.isCovariantDerivativeOnUniv.zero (x := x))
  ext v
  simp [dbar_apply,h']

theorem energy_nonneg (V : TM) (x : X) : 0 ≤ energy K V V x := by
  apply Finset.sum_nonneg
  intro i _
  by_cases hv : dbar K V x (g.orthonormalBasis x i) = 0
  · simp [hv]
  exact (g.pos _ _ hv).le

theorem energy_support (V : TM) (hW : ContMDiff Iᵣ IT ∞ (T% W))
    (hc : HasCompactSupport W) : HasCompactSupport (energy K V W) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by simp [energy,dbar_zero K hW hn])

theorem extend_reg (b : TX x) : SmoothField (FiberBundle.extend H b) x := by
  obtain ⟨s,hs,h⟩ := FiberBundle.exists_contMDiffOn_extend Iᵣ H (k := ∞) b
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
  exact h.contMDiffAt hy

theorem nabla_zero (hV : ContMDiff Iᵣ IT ∞ (T% V)) (hx : x ∉ tsupport V) (a b : TX x) :
    nabla K V x a b = 0 := by
  let B := FiberBundle.extend H b
  have he : (fun y => dbar K V y (B y)) =ᶠ[𝓝 x] (0:TM) := by
    filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hx] with y hy
    simp [dbar_zero K hV hy]
  have h := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((dbar_smoothAt K (hV x) (extend_reg b).self_of_nhds).mdifferentiableAt (by simp))
    (Bundle.mdifferentiableAt_zeroSection ..) (by simp) he
  have h' := h.trans (D.connection.isCovariantDerivativeOnUniv.zero (x := x))
  unfold nabla
  dsimp only
  rw [h',dbar_zero K hV hx]
  simp

theorem weightedLaplacian_support (θ : X → ℝ) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (hc : HasCompactSupport V) : HasCompactSupport (weightedLaplacian K θ V) := by
  refine HasCompactSupport.of_support_subset_isCompact hc.isCompact fun x hx => ?_
  by_contra hn
  exact hx (by simp [weightedLaplacian,nabla_zero K hV hn,dbar_zero K hV hn])

theorem form_smooth (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    IsSmoothCovariantTensor (form K V) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => TX x) ℝ :=
      { toFun := fun v => g.inner x (dbar K V x (v 0)) (v 1)
        map_update_add' := by intro _ v i a b; fin_cases i <;> simp [map_add]
        map_update_smul' := by intro _ v i c a; fin_cases i <;> simp }
    exact ⟨A,fun _ => rfl⟩
  intro U hU B hB x hx
  have h (i : Fin 2) := (hB i x hx).contMDiffAt (hU.mem_nhds hx)
  have hi := ((g.contMDiff x).clm_bundle_apply (dbar_smoothAt K (hV x) (h 0))).clm_bundle_apply (h 1)
  exact (show ContMDiffAt Iᵣ R ∞ (fun y => g.inner y (dbar K V y (B 0 y)) (B 1 y)) x
    from by simpa using (Bundle.contMDiffAt_totalSpace.mp hi).2).contMDiffWithinAt

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
