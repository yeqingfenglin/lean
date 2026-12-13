import CriticalMT.WeakApprox
import CriticalMT.WeakStability
import CriticalMT.WeakBoundary
import CriticalMT.WeakEquation

/-!
# Continuity of finite-energy solutions on the closed ball

At each point we select just one smooth test. The stability estimate
makes its downward translate a global minorant. This gives the missing
lower semicontinuity, while the quadratic barrier controls the boundary.
-/
set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
open KEBall KEBall.BedfordTaylor KEBall.Cegrell KEBall.MoserTrudinger
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace CriticalMT.Weak
variable {n : ℕ} {u : ComplexModel n → EReal} {w : ComplexModel n → ℝ} {Λ : ℝ}

theorem continuous_of_density (hn : 0 < n) (hw : IsE0 (complexUnitBall n) w)
    {A : ℝ} (hA : 0 < A)
    (hb : ∀ x ∈ complexUnitBall n, A * ballQuadratic n x ≤ w x)
    (hd : ∀ S : Set (ComplexModel n), S ⊆ complexUnitBall n → MeasurableSet S →
      (topMeasure hw.locallyBoundedPsh S).toReal ≤ A^n * (ballVolume S).toReal) :
    ContinuousOn w (complexUnitBall n) := by
  intro x hx
  apply tendsto_order.mpr
  constructor
  · intro b h
    let ε := (w x - b)/5
    have he : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
    obtain ⟨δ,hδ,hcomp⟩ := stability hn hw (pow_pos hA n) hd he
    obtain ⟨v,hv,hc,hx',hl⟩ := near_test hn hw hA hb he hδ hx
    have hpx : b + 3*ε < v x := by unfold ε at *; linarith
    filter_upwards [self_mem_nhdsWithin,(hc.continuousWithinAt (x := x)).eventually
      (lt_mem_nhds hpx)] with y hy hy'
    exact lt_of_lt_of_le (by linarith : b < v y - 3*ε) (hcomp v hv hc hl y hy)
  · intro b h
    filter_upwards [hw.psh.upperSemicontinuousOn x hx (b:EReal)
      (EReal.coe_lt_coe_iff.mpr h)] with y hy
    exact EReal.coe_lt_coe_iff.mp hy

/-- Extend the real representative by zero outside the open unit ball. -/
def extension (u : ComplexModel n → EReal) : ComplexModel n → ℝ :=
  (complexUnitBall n : Set (ComplexModel n)).indicator (fun x => (u x).toReal)

theorem Solution.mem_E0 (hn : 0 < n) (h : Solution Λ u) :
    IsE0 (complexUnitBall n) (fun x => (u x).toReal) :=
  Weak.mem_E0 hn h.mem (h.coeff_pos hn) h.equation

theorem Solution.interior (hn : 0 < n) (h : Solution Λ u) :
    ContinuousOn (fun x => (u x).toReal) (complexUnitBall n) := by
  obtain ⟨A,hA,hb,hd⟩ := boundary_control hn h.mem (h.coeff_pos hn) h.equation
  rw [MA_eq_bounded hn h.mem (h.coeff_pos hn) h.equation] at hd
  exact continuous_of_density hn (h.mem_E0 hn) hA hb hd

theorem Solution.continuous (hn : 0 < n) (h : Solution Λ u) :
    Continuous (extension u) := by
  let B : Set (ComplexModel n) := complexUnitBall n
  have ho : IsOpen B := (complexUnitBall n).isOpen
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ B
  · have ht := (h.interior hn x hx).continuousAt (ho.mem_nhds hx)
    apply ht.congr
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (indicator_of_mem hy (fun z => (u z).toReal)).symm
  change Tendsto (extension u) (𝓝 x) (𝓝 (B.indicator (fun y => (u y).toReal) x))
  rw [indicator_of_notMem hx]
  by_cases hc : x ∈ closure B
  · have hf : x ∈ frontier B := by rw [frontier,ho.interior_eq]; exact ⟨hc,hx⟩
    have he : 𝓝[B] x ⊔ 𝓝[Bᶜ] x = 𝓝 x := by
      rw [← nhdsWithin_union,union_compl_self,nhdsWithin_univ]
    rw [← he]
    apply tendsto_sup.mpr
    constructor
    · apply ((h.mem_E0 hn).boundary x hf).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (indicator_of_mem hy (fun z => (u z).toReal)).symm
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (indicator_of_notMem (show y ∉ B from hy) (fun z => (u z).toReal)).symm
  apply tendsto_const_nhds.congr'
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
  exact (indicator_of_notMem (show y ∉ B from fun h => hy (subset_closure h))
    (fun z => (u z).toReal)).symm

theorem Solution.agrees (hn : 0 < n) (h : Solution Λ u) :
    ∀ x ∈ complexUnitBall n, (extension u x : EReal) = u x := by
  intro x hx
  rw [extension,indicator_of_mem hx]
  exact (real_valued hn h.mem (h.coeff_pos hn) h.equation).1 x hx

end CriticalMT.Weak
