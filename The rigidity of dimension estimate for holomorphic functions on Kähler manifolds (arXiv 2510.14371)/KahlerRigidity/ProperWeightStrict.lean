import KahlerRigidity.ProperWeightPatches
import KahlerRigidity.RichbergGeometry

/-!
# Strictification of a smooth plurisubharmonic exhaustion

Given any smooth strictly plurisubharmonic function, use affine bands
and the Richberg gluing theorem to obtain one within two units of the
original exhaustion. The auxiliary function has no growth restriction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
namespace KahlerRigidity.Richberg.AffineBand

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {U W : X → ℝ}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace Iᵣ

private theorem piece {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (b c : ℝ)
    (x : X) (v : TX x) :
    K.planeTrace (fun y => b + c * u y) x v = c * K.planeTrace u x v := by
  have hc : SmoothGerm m (fun y => c * u y) x := Eventually.of_forall (contMDiff_const.mul hu)
  rw [K.planeTrace_add (Eventually.of_forall (fun _ => contMDiffAt_const)) hc,
    planeTrace_constant,zero_add,planeTrace_scale]

theorem strictify (hu : ContMDiff Iᵣ R ∞ U) (hn : ∀ x, 0 ≤ U x)
    (hc : ∀ t : ℝ, IsCompact {x | U x ≤ t}) (ht : ∀ x v, 0 ≤ K.planeTrace U x v)
    (hw : ContMDiff Iᵣ R ∞ W) (hp : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v) :
    ∃ Φ : X → ℝ, ContMDiff Iᵣ R ∞ Φ ∧ (∀ x, Φ x ∈ Icc (U x) (U x + 2)) ∧
      ∀ x v, v ≠ 0 → 0 < K.planeTrace Φ x v := by
  obtain ⟨a,A,ha,he⟩ := patches hu.continuous hn hc hw.continuous
  have h₁ (j : ℕ) : ContMDiff Iᵣ R ∞ (fun x => line j (U x)) :=
    contMDiff_const.add (contMDiff_const.mul hu)
  have h₂ (j : ℕ) : ContMDiff Iᵣ R ∞ (fun x => 3 / (2 * scale j) + a j * W x) :=
    contMDiff_const.add (contMDiff_const.mul hw)
  have hs (j : ℕ) : ContMDiffOn Iᵣ R ∞ (A.branch j) (A.domain j) := by
    rw [he]
    exact ((h₁ j).add (h₂ j)).contMDiffOn
  refine ⟨A.glue,A.smooth hs,fun x => ?_,A.strict K hs ?_⟩
  · have hh := A.bounds x
    have hu₁ : 0 < U x + 1 := by linarith [hn x]
    have hle : 1 / (U x + 1) ≤ 1 := by rw [div_le_iff₀ hu₁]; linarith [hn x]
    simp only [mem_Icc, profile] at hh
    exact ⟨by linarith [one_div_pos.mpr hu₁],by linarith⟩
  · intro j x _ v hv
    rw [he]
    unfold branch
    rw [K.planeTrace_add (Eventually.of_forall (h₁ j)) (Eventually.of_forall (h₂ j))]
    unfold line
    rw [piece K hu,piece K hw]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (slope_nonneg (Nat.cast_nonneg _)) (ht x v))
      (mul_pos (ha j) (hp x v hv))

end KahlerRigidity.Richberg.AffineBand
