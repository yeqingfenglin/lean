import KahlerRigidity.UniformWeight
import KahlerRigidity.ChengYauMetric

/-!
# Harnack inequality and regularized logarithms for division

The Harnack argument extends the one on curves to every dimension with
nonnegative Ricci curvature. The logarithms are the one-coordinate
case of the global plurisubharmonic weights.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open PoincareMT Set Filter Metric Real
open scoped Manifold ContDiff Bundle Topology NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "R" => 𝓘(ℝ, ℝ)


theorem harnack (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    {x y : X} {r : ℝ} (hr : 0 < r) (hy : dist x y ≤ r) {u : X → ℝ}
    (hu : ∀ z, dist x z < 2*r → ContMDiffAt (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u z)
    (hΔ : ∀ z, dist x z < 2*r → D.laplacian u z = 0)
    (hpos : ∀ z, dist x z < 2*r → 0 < u z) :
    u y ≤ exp (ChengYau.positiveConstant m) * u x := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let U := {z | dist x z < 2*r}
  let V := {z | dist x z ≤ r}
  have ho : IsOpen U := isOpen_lt (continuous_const.dist continuous_id) continuous_const
  have hv : IsClosed V := isClosed_le (continuous_const.dist continuous_id) continuous_const
  obtain ⟨χ,hzero,hone,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 (m+1)) (n:=⊤) ho.isClosed_compl hv (Set.disjoint_left.mpr
      (fun _ hz h => hz ((show _ ≤ r from h).trans_lt (by linarith) : _ < 2*r)))
  let F (z : X) := χ z * log (u z)
  have hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F := by
    intro z
    by_cases hz : z ∈ U
    · exact χ.contMDiff.contMDiffAt.mul
        ((contDiffAt_log.mpr (hpos z hz).ne').comp_contMDiffAt (hu z hz))
    · apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show z ∈ Uᶜ from hz))] with w hw
      simp [F,hw]
  have heq (z : X) (hz : dist x z ≤ r) : F =ᶠ[𝓝 z] log ∘ u := by
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet (show z ∈ V from hz))] with w hw
    simp [F,hw]
  have hC := ChengYau.positiveConstant_pos m
  let L : ℝ≥0 := ⟨ChengYau.positiveConstant m * (r⁻¹ + 0),by positivity⟩
  have hgrad (z : X) (hz : dist x z ≤ r) : g.tangentNorm z (g.gradient F z) ≤ L := by
    rw [RiemannianMetric.gradient, Poincare.mvfderiv_eq_of_eventuallyEq (heq z hz)]
    exact ChengYau.log_gradient_le D hm hc le_rfl (by simpa using hb)
      hr (u:=u) (p:=x) (fun w hw => (hu w (by rw [hd]; exact hw)).contMDiffWithinAt)
      (fun w hw => hΔ w (by rwa [hd])) (fun w hw => hpos w (by rwa [hd]))
      (by rwa [← hd])
  have h := g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall hc hF x y (L:=L)
    (fun z hz => hgrad z (by rw [dist_comm x z,hd]; exact le_trans hz (by rwa [← hd])))
  rw [(heq y hy).self_of_nhds, (heq x (by simpa using hr.le)).self_of_nhds,
    Function.comp_apply,Function.comp_apply, ← hd] at h
  have hle := h.trans (mul_le_mul_of_nonneg_left hy L.property)
  change _ ≤ ChengYau.positiveConstant m * (r⁻¹ + 0) * r at hle
  rw [add_zero,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one] at hle
  have hlog := exp_le_exp.mpr (sub_le_iff_le_add.mp ((le_abs_self _).trans hle))
  rwa [exp_log (hpos y (by linarith)),exp_add,
    exp_log (hpos x (by rw [dist_self]; positivity))] at hlog

open UniformWeight

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [ConnectedSpace X] in
theorem log_subharmonic (ha : K.AtlasCompatible n) {f : X → ℂ}
    (hf : MDifferentiable Iₙ 𝓘(ℂ, ℂ) f) {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff Iᵣ R ∞ (fun z => log (δ + ‖f z‖^2)) ∧
      ∀ z, 0 ≤ D.laplacian (fun x => log (δ + ‖f x‖^2)) z := by
  let F := fun z (_ : Fin 1) => f z
  have hF : HolomorphicTuple K F := fun _ => K.smooth_and_linear ha hf
  have he : (fun z => log (δ + ‖f z‖^2)) = UniformWeight.weight F δ := by
    funext z
    simp [UniformWeight.weight,UniformWeight.squareSum,F]
  rw [he]
  have hs := UniformWeight.weight_smooth K hF hδ
  refine ⟨hs,fun z => ?_⟩
  have hsum : 0 ≤ D.laplacian (UniformWeight.weight F δ) z + D.laplacian (UniformWeight.weight F δ) z := by
    nth_rw 2 [K.laplacian_eq_sum_rotated (hs z)]
    unfold LeviCivitaData.laplacian
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => UniformWeight.weight_psh K hF hδ z _
  linarith

end KahlerRigidity.Liu.ParallelComplexStructure.Division
