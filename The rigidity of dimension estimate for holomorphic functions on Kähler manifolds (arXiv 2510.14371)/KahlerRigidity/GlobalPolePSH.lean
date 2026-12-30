import KahlerRigidity.ContactTrace
import KahlerRigidity.GlobalPoleBounds

/-!
# Uniform positivity after adding a strict background potential

All losses in the plane trace occur in a fixed compact set. The lower
bound away from the center is independent of the regularization scale.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {K : ParallelComplexStructure D}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

local notation "TX" => TangentSpace (𝓡 m)

namespace PoleData

variable {p : X} {U : Set X} (P : K.PoleData p U)

private theorem scale_trace (a : ℝ) (f : X → ℝ) (x : X) (v : TX x) :
    K.planeTrace (fun y => a * f y) x v = a * K.planeTrace f x v := by
  simp only [planeTrace,D.hessian_const_mul,mul_add]

private theorem uniform_lower (K : ParallelComplexStructure D)
    {S : Set X} (hS : IsCompact S) {f : X → ℝ}
    (hs : ∀ x ∈ S, ContMDiffAt Iᵣ R ∞ f x) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ S, ∀ v, -(A * g.inner x v v) ≤ K.planeTrace f x v := by
  obtain ⟨A,hA,hu⟩ := K.compact_trace_upper (f:=fun x => -1 * f x) hS
    (fun x hx => contMDiffAt_const.mul (hs x hx))
  refine ⟨A,hA,fun x hx v => ?_⟩
  have h := hu x hx v
  rw [scale_trace,neg_one_mul] at h
  exact neg_le.mp h

theorem uniform_trace_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x ∈ P.S, ∀ v,
      -(A * g.inner x v v) ≤ K.planeTrace (P.weight ε) x v := by
  obtain ⟨A,hA,h₁⟩ := uniform_lower K (P.compact.diff isOpen_ball)
    (f:=Real.log ∘ P.Q) (fun _ hx => P.log_pos_off hx)
  obtain ⟨B,hB,h₂⟩ := uniform_lower K P.compact (f:=P.φ) (fun y _ => P.cutoff y)
  refine ⟨A+B,add_pos hA hB,fun ε hε x hx v => ?_⟩
  have hv : 0 ≤ g.inner x v v := by
    by_cases h : v = 0
    · simp [h]
    exact (g.pos x v h).le
  have hm := mul_nonneg hA.le hv
  have hlog : -(A * g.inner x v v) ≤
      K.planeTrace (fun y => Real.log (ε + P.Q y)) x v := by
    by_cases hy : x ∈ ball p P.r
    · exact (neg_nonpos.mpr hm).trans (P.trace x hy ε hε.1 v)
    have hpx := P.pos x (by rintro rfl; exact hy (mem_ball_self P.radius))
    exact K.pole_shift_lower P.smooth hpx hε.1 v hm (h₁ x ⟨hx,hy⟩ v)
  obtain ⟨hl,hu⟩ := correction hε
  have hφ : SmoothGerm m (fun y => Real.log (ε + 1) * P.φ y) x :=
    Eventually.of_forall fun y => contMDiffAt_const.mul (P.cutoff y)
  unfold weight
  rw [K.planeTrace_add (Eventually.of_forall (P.log_smooth hε.1)) hφ,scale_trace]
  linarith only [hlog,mul_le_mul_of_nonneg_left (h₂ x hx v) hl,
    mul_le_mul_of_nonneg_right hu (mul_nonneg hB.le hv)]

theorem psh_background {W : X → ℝ}
    (hW : ContMDiff Iᵣ R ∞ W) (ht : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x v,
      0 ≤ K.planeTrace (fun y => B * W y + P.weight ε y) x v := by
  obtain ⟨a,ha,h₁⟩ := K.compact_trace_lower P.compact (fun x _ => hW x) (fun x _ => ht x)
  obtain ⟨A,hA,h₂⟩ := P.uniform_trace_bound
  let B := A/a
  have hB : 0 < B := div_pos hA ha
  refine ⟨B,hB,fun ε hε x v => ?_⟩
  by_cases hx : x ∈ P.S
  · have hs : SmoothGerm m (fun y => B * W y) x :=
      Eventually.of_forall fun y => contMDiffAt_const.mul (hW y)
    rw [K.planeTrace_add hs (Eventually.of_forall (P.weight_smooth hε.1)),scale_trace]
    have hh := mul_le_mul_of_nonneg_left (h₁ x hx v) hB.le
    rw [← mul_assoc,show B * a = A from div_mul_cancel₀ _ ha.ne'] at hh
    linarith only [hh,h₂ ε hε x hx v]
  · have he : (fun y => B * W y + P.weight ε y) =ᶠ[𝓝 x] fun y => B * W y := by
      filter_upwards [P.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [P.weight_zero ε hy,add_zero]
    rw [K.planeTrace_local he,scale_trace]
    apply mul_nonneg hB.le
    by_cases h : v = 0
    · simp [h,planeTrace,D.hessian_eq_inner_connection_gradient (hW x)]
    exact (ht x v h).le

end PoleData
end KahlerRigidity.Liu.ParallelComplexStructure
