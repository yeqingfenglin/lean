import Applications.ConeProperBounds
import Applications.ConeProperOuter
import KahlerRigidity.DomainSupport

/-!
# Large plurisubharmonic weights with polynomial exponential bound

At a prescribed ratio T, the error in the sharp potential is chosen
small enough that its logarithm remains strictly plurisubharmonic even
on the outer ball. Only the starting scale depends on T.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


namespace AtInfinity

open KahlerRigidity.Richberg

variable {K} {p x y : X} {R S δ T t s A c C : ℝ} {u w : X → ℝ}


structure LogWeight (K : ParallelComplexStructure D) (p : X) (R T : ℝ) (w : X → ℝ) : Prop where
  smooth : ContMDiff Iᵣ IR ∞ w
  strict : ∀ y v, v ≠ 0 → 0 < K.planeTrace w y v
  levi : ∀ y, dist p y ≤ 2*R → ∀ v, 1/(16*R^2)*g.inner y v v ≤ K.planeTrace w y v
  near : ∀ y, dist p y ≤ R/100 → w y ≤ 11/10000
  far : ∀ y, 7*R/10 ≤ dist p y → dist p y ≤ 2*R → 14/10000 ≤ w y
  upper : ∀ t ∈ Icc 1 T, ∀ y, dist p y ≤ 2*t*R → w y ≤ Real.log (4*t^2)

theorem log_weight_exists [ConnectedSpace X] (K : ParallelComplexStructure D)
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (p : X) (hT : 1 < T) :
    ∀ᶠ R : ℝ in atTop, ∃ w, LogWeight K p R T w := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let δ := 1/(1000 * (10*T)^2)
  have hT₀ := zero_lt_one.trans hT
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : Tendsto (fun R : ℝ => 10*T*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h₂ : Tendsto (fun R : ℝ => 3*T*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hout := cone_outer K hm hdim hc hd hb hvol p
  filter_upwards [eventually_gt_atTop 0,h₁.eventually
    (K.sharp_cone_potential_of_volume hm hdim hc hd hb hvol p hδ),
    h₂.eventually (hout.extend K)] with R hR hu' hext
  obtain ⟨u,hu⟩ := hu'
  let S := 10*T*R
  have hTR : R ≤ T*R := le_mul_of_one_le_left hR.le hT.le
  have hS : R ≤ S := by unfold S; linarith
  have he : δ*S^2 ≤ R^2/1000 := by
    apply le_of_eq
    unfold S δ
    field_simp
  have hsub : closedBall p (2*(3*T*R)) ⊆ ball p S :=
    closedBall_subset_ball (by unfold S; linarith)
  have hpos (z : X) (hz : z ∈ ball p S) := (shifted_bounds hu hR hS hδ he hz).1
  have hsm : ContMDiffOn Iᵣ IR ∞ (radialLog R u) (ball p S) := by
    intro z hz
    have hu' : ContMDiffAt Iᵣ IR ∞ (fun t => R^2 + u t) z :=
      contMDiffAt_const.add (hu.smooth z)
    have hl : ContMDiffAt IR IR ∞ Real.log (R^2 + u z) :=
      (Real.contDiffAt_log.mpr (hpos z hz).ne').contMDiffAt
    exact ((hl.comp z hu').sub contMDiffAt_const).contMDiffWithinAt
  obtain ⟨F,hF,_,heq⟩ := UniformWeight.weight_extension isOpen_ball hsm
    (isCompact_closedBall _ _) hsub
  have hf (z : X) (hz : z ∈ closedBall p (2*(3*T*R))) (v : TX z) (hv : v ≠ 0) :
      0 < K.planeTrace F z v := by
    rw [K.planeTrace_local (heq z hz)]
    exact pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos hR) (g.pos _ _ hv)).trans_le
      (log_trace hu hR hS hδ he (hsub hz) v)) (sq_nonneg _)
  obtain ⟨w,hw,hws,hwt,_⟩ := hext F hF hf
  have hlocal (z : X) (hz : dist p z ≤ 2*T*R) :
      z ∈ ball p S ∧ w =ᶠ[𝓝 z] radialLog R u := by
    have hz' : z ∈ ball p (3*T*R) := by rw [mem_ball,dist_comm]; linarith
    have hz'' : z ∈ closedBall p (2*(3*T*R)) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz')
    refine ⟨hsub hz'',EventuallyEq.trans ?_ (heq z hz'')⟩
    filter_upwards [isOpen_ball.mem_nhds hz'] with y hy using hw (ball_subset_closedBall hy)
  refine ⟨w,hws,hwt,?_,?_,?_,?_⟩
  · intro z hz v
    obtain ⟨hz',hw'⟩ := hlocal z (by linarith)
    rw [K.planeTrace_local hw']
    exact log_levi hu hR hS hδ he hz' hz v
  · intro z hz
    obtain ⟨hz',hw'⟩ := hlocal z (by linarith)
    exact hw'.self_of_nhds.trans_le (log_near hu hR hS hδ he hz' hz)
  · intro z hz₁ hz₂
    obtain ⟨hz',hw'⟩ := hlocal z (by linarith)
    exact (log_far hu hR hS hδ he hz' hz₁).trans_eq hw'.self_of_nhds.symm
  · intro t ht z hz
    obtain ⟨hz',hw'⟩ := hlocal z (by linarith only [hz,mul_le_mul_of_nonneg_right ht.2 hR.le])
    exact hw'.self_of_nhds.trans_le (log_upper hu hR hS hδ he ht.1 hz' hz)

end AtInfinity

end CheegerColding.ConePotential
