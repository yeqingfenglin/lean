import CriticalMT.WeakBounded
import CriticalMT.WeakBarrier
import CriticalMT.WeakQuadratic

/-! # Boundary behavior of finite-energy mean field solutions -/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak
variable {n : ℕ} {u : ComplexModel n → EReal} {c : ℝ}

theorem boundary_control (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c)
    (he : domainMA hu = rhs u c) :
    ∃ A : ℝ, 0 < A ∧
      (∀ x ∈ complexUnitBall n, A * ballQuadratic n x ≤ (u x).toReal) ∧
      ∀ S : Set (ComplexModel n), S ⊆ complexUnitBall n → MeasurableSet S →
        (domainMA hu S).toReal ≤ A^n * (ballVolume S).toReal := by
  obtain ⟨M,_,hb⟩ := bounded hn hu hc he
  obtain ⟨A,hA,h⟩ := barrier_exists hn hu hc hb
  rw [← he] at h
  have hv := (ballQuadratic_isE0 n).const_mul hA
  refine ⟨A,hA,fun x hx => ?_,fun S hSB hS => ?_⟩
  · rw [← EReal.coe_le_coe_iff,(real_valued hn hu hc he).1 x hx]
    exact barrier_le hn hu hv (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)) h x hx
  have hle : domainMA hu S ≤ topMeasure hv.locallyBoundedPsh S :=
    (show domainMA hu S ≤ domainMA hu S + _ from le_self_add).trans (h S)
  apply le_trans (ENNReal.toReal_mono (ne_of_lt ((measure_mono (subset_univ S)).trans_lt hv.finiteMass)) hle)
  rw [topMeasure_const_mul_ballQuadratic hA,Measure.smul_apply,smul_eq_mul,
    ballVolume_eq hS,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  rw [mul_comm _ (A^n),mul_assoc]
  rw [Measure.restrict_apply hS,inter_eq_self_of_subset_left hSB]

theorem mem_E0 (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c)
    (he : domainMA hu = rhs u c) :
    IsE0 (complexUnitBall n) (fun x => (u x).toReal) := by
  obtain ⟨A,hA,hb,_⟩ := boundary_control hn hu hc he
  apply ((ballQuadratic_isE0 n).const_mul hA).of_ge hn (real_valued hn hu hc he).2 _ hb
  intro x hx
  rw [← EReal.coe_le_coe_iff,(real_valued hn hu hc he).1 x hx,EReal.coe_zero]
  exact hu.nonpositive_unitBall hn x hx

theorem boundary_zero (hn : 0 < n) (hu : IsE1 (complexUnitBall n) u) (hc : 0 < c)
    (he : domainMA hu = rhs u c) (z : ComplexModel n)
    (hz : z ∈ frontier (complexUnitBall n : Set (ComplexModel n))) :
    Tendsto u (𝓝[complexUnitBall n] z) (𝓝 0) := by
  have ht := (continuous_coe_real_ereal.tendsto _).comp ((mem_E0 hn hu hc he).boundary z hz)
  rw [EReal.coe_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (real_valued hn hu hc he).1 y hy

end CriticalMT.Weak
