import KahlerRigidity.GrowthRamp

/-!
# Improving a potential on one more annulus

The correction is nonnegative everywhere. It is zero on the inner
ball and has positive value and positive Levi form on the entire
outer annulus. Its coefficient can therefore be chosen to enforce
both strictness and an exhaustion bound.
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

theorem boost_on_compact {S : Set X} (hc : IsCompact S)
    (hf : ContMDiff Iᵣ R ∞ f) (hu : ContMDiff Iᵣ R ∞ u)
    (hp : ∀ x ∈ S, 0 < u x)
    (ht : ∀ x ∈ S, ∀ v, v ≠ 0 → 0 < K.planeTrace u x v)
    (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, b ≤ f x + C * u x ∧
      ∀ v, v ≠ 0 → 0 < K.planeTrace (fun y => f y + C * u y) x v := by
  obtain ⟨ε,hε,he⟩ := K.compact_trace_lower hc (fun x _ => hu x) ht
  obtain ⟨A,hA,ha⟩ := compact_planeTrace_bound K hc hf
  obtain ⟨M,hm⟩ := hc.exists_bound_of_continuousOn
    (((continuous_const (y := b)).sub hf.continuous).continuousOn.div hu.continuous.continuousOn
      (fun x hx => (hp x hx).ne'))
  let C := |M| + (A + 1) / ε
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun x hx => ⟨?_,fun v hv => ?_⟩⟩
  · have h : (b - f x) / u x ≤ C := by
      refine (le_abs_self _).trans ?_
      have hh := hm x hx
      rw [Real.norm_eq_abs] at hh
      exact hh.trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    linarith only [(div_le_iff₀ (hp x hx)).mp h]
  · have hCu : SmoothGerm m (fun y => C * u y) x :=
      Eventually.of_forall (contMDiff_const.mul hu)
    rw [K.planeTrace_add (Eventually.of_forall hf)
          hCu,planeTrace_scale]
    have he' : A < C * ε := by
      unfold C
      rw [add_mul, div_mul_cancel₀ _ hε.ne']
      linarith only [mul_nonneg (abs_nonneg M) hε.le]
    have hc' := mul_lt_mul_of_pos_right he' (g.pos x v hv)
    have hh := mul_le_mul_of_nonneg_left (he x hx v) hC.le
    linarith only [(abs_le.mp (ha x hx v)).1,hh,hc']

end KahlerRigidity.Liu.ParallelComplexStructure
