import KahlerRigidity.ExtremalSplitGreen
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff
import CheegerColding.MeanBound

/-!
# Spatial integrations by parts on a fixed ball

The tests need vanish only on an annulus inside the ball. This is
important because the potential is controlled only on the chosen ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

open PoincareMT PoincareMT.LeviCivitaData KahlerRigidity.ExtremalSplit
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "Iᵣ" => (𝓡 m)
local notation "I₀" => 𝓘(ℝ,ℝ)
local notation "TX" => TangentSpace (𝓡 m)

variable {F v : X → ℝ} {p : X} {s r : ℝ}

def green (D : LeviCivitaData g) (F v : X → ℝ) (x : X) : ℝ :=
  F x * D.laplacian v x + pairing D F v x

theorem green_continuous (D : LeviCivitaData g)
    (hF : ContMDiff Iᵣ I₀ ∞ F) (hv : ContMDiff Iᵣ I₀ ∞ v) :
    Continuous (green D F v) :=
  (hF.continuous.mul (D.contMDiff_laplacian hv).continuous).add
    (pairing_smooth D hF hv).continuous

variable [MeasurableSpace X] [BorelSpace X]

structure Cancels (μ : Measure X) (S : Set X) (F : X → ℝ) : Prop where
  integrable : IntegrableOn F S μ
  zero : (∫ x in S, F x ∂μ) = 0

omit [BorelSpace X] [IsManifold (𝓡 m) ∞ X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [MetricSpace X] in
theorem Cancels.combine {μ : Measure X} {S : Set X}
    (hF : Cancels μ S F) (hv : Cancels μ S v) (a b : ℝ) :
    Cancels μ S (fun x => a*F x + b*v x) := by
  refine ⟨(hF.integrable.const_mul _).add (hv.integrable.const_mul _),?_⟩
  rw [integral_add (hF.integrable.const_mul _) (hv.integrable.const_mul _),
    integral_const_mul,integral_const_mul,hF.zero,hv.zero]
  ring

theorem green_cancels [ProperSpace X] (D : LeviCivitaData g)
    (hF : ContMDiff Iᵣ I₀ ∞ F) (hv : ContMDiff Iᵣ I₀ ∞ v)
    (hs : s < r) (h : ∀ x ∈ ball p r, x ∉ closedBall p s → F x = 0) :
    Cancels g.volumeMeasure (ball p r) (green D F v) := by
  have hc := green_continuous D hF hv
  refine ⟨integrable_ball_of_continuous hc p r,?_⟩
  obtain ⟨χ,hχ,hχc,hsub,_,hone,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I:=Iᵣ) (isCompact_closedBall p s) isOpen_ball (closedBall_subset_ball hs)
  have hb : boundary D χ F v = 0 := by
    unfold boundary
    suffices (fun x => F x * pairing D χ v x) = (fun _ => 0) by rw [this,integral_zero]
    funext x
    by_cases hx : x ∈ closedBall p s
    · have hh : χ =ᶠ[𝓝 x] fun _ => 1 := hone.filter_mono (nhds_le_nhdsSet hx)
      have hz : D.gradient χ x = 0 := by
        rw [gradient,Poincare.mvfderiv_eq_of_eventuallyEq hh,mvfderiv_const,map_zero]
      simp [pairing,hz]
    by_cases hxs : x ∈ tsupport χ
    · rw [h x (hsub hxs) hx,zero_mul]
    simp [pairing,D.gradient_eq_zero_of_notMem_tsupport hxs]
  have he := weighted_green D hχ hχc hF hv
  rw [hb,add_zero,←avg_add g (u:=fun x => F x * D.laplacian v x) hχ.continuous hχc
    (hF.continuous.mul (D.contMDiff_laplacian hv).continuous)
    (pairing_smooth D hF hv).continuous] at he
  change avg g χ (green D F v) = 0 at he
  rw [←he,avg,←integral_indicator measurableSet_ball]
  congr 1
  funext x
  by_cases hx : x ∈ ball p r
  · rw [indicator_of_mem hx]
    by_cases hx' : x ∈ closedBall p s
    · have hh : χ x = 1 := (hone.filter_mono (nhds_le_nhdsSet hx')).self_of_nhds
      rw [hh,one_mul]
    have hts : x ∉ tsupport F := by
      intro hts
      obtain ⟨y,⟨hy,hy'⟩,hy''⟩ := mem_closure_iff_nhds.mp hts _
        (inter_mem (isOpen_ball.mem_nhds hx) (isClosed_closedBall.isOpen_compl.mem_nhds hx'))
      exact hy'' (h y hy hy')
    simp [green,h x hx hx',pairing,D.gradient_eq_zero_of_notMem_tsupport hts]
  rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx),zero_mul]

end CheegerColding.RadialFrequency
