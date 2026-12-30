import KahlerRigidity.RichbergBranch
import KahlerRigidity.EnvelopeUniform

/-!
# Convex cutoffs of local plurisubharmonic potentials

The convex ramp vanishes to infinite order on a half-line and preserves
strict positivity wherever its slope is positive.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.Richberg

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {f u : X → ℝ} {r : ℝ} {p : X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace Iᵣ

theorem planeTrace_ramp (hu : ContMDiff Iᵣ R ∞ u) (b : ℝ) (x : X) (v : TX x) :
    expNegInvGlue (u x - b) * K.planeTrace u x v ≤
      K.planeTrace (fun y => ramp (u y - b)) x v := by
  let a := expNegInvGlue (u x - b)
  have hF : SmoothGerm m (fun y => a * u y) x :=
    Eventually.of_forall fun y => contMDiffAt_const.mul (hu y)
  have hG : SmoothGerm m (fun y => ramp (u y - b)) x :=
    Eventually.of_forall (ramp_smooth.contMDiff.comp (hu.sub contMDiff_const))
  have hmax : IsLocalMax (fun y => a * u y - ramp (u y - b)) x := by
    filter_upwards with y
    change a * u y - ramp (u y - b) ≤ a * u x - ramp (u x - b)
    unfold a
    linarith only [supporting_line (u x - b) (u y - b)]
  have hc := (smooth_contact D hF hG hmax).2
  have he : K.planeTrace (fun y => a * u y) x v ≤ K.planeTrace (fun y => ramp (u y - b)) x v :=
    add_le_add (hc v) (hc (K.J x v))
  rw [planeTrace_scale] at he
  exact he

theorem ramp_preserves_strict (hu : ContMDiff Iᵣ R ∞ u)
    {x : X} {v : TX x} (ht : 0 < K.planeTrace u x v)
    {b : ℝ} (hb : b < u x) : 0 < K.planeTrace (fun y => ramp (u y - b)) x v :=
  (mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hb)) ht).trans_le (K.planeTrace_ramp hu b x v)

theorem ramp_preserves_nonneg (hu : ContMDiff Iᵣ R ∞ u)
    {x : X} {v : TX x} (ht : 0 ≤ K.planeTrace u x v)
    (b : ℝ) : 0 ≤ K.planeTrace (fun y => ramp (u y - b)) x v :=
  (mul_nonneg (expNegInvGlue.nonneg _) ht).trans (K.planeTrace_ramp hu b x v)

end KahlerRigidity.Liu.ParallelComplexStructure
