import PDEWeak.Bounded
import PshLines.PlurisubharmonicLimits

/-!
# Continuous plurisubharmonic extension across the sphere

The quadratic lower barrier on the ball becomes the exterior branch of a
global potential. Raising the barrier slightly gives a genuine collar where
the maximum equals the exterior branch. A decreasing limit removes the shift.
-/

set_option autoImplicit false

open Filter Metric Set TopologicalSpace
open scoped Topology
open PshLines KEBall KEBall.BedfordTaylor KEBall.Cegrell CriticalMT
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn isSmoothPshOn_norm_sq)

namespace PDEWeak

variable {n : ℕ} {Λ : ℝ} {u : ComplexModel n → ℝ}

/-- A continuous potential that equals a global PSH lower barrier outside
an open set and is PSH inside is PSH everywhere. -/
theorem locallyBoundedPsh_of_exterior_barrier {Ω : Opens (ComplexModel n)}
    {b v : ComplexModel n → ℝ} (hu : IsLocallyBoundedPshOn Ω u)
    (hb : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) b)
    (hbc : Continuous b) (hvc : Continuous v) (hin : EqOn v u Ω)
    (hout : ∀ x ∉ Ω, v x = b x) (hle : ∀ x, b x ≤ v x) :
    IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v := by
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hanti : Antitone ε := fun _ _ hij => one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q (j : ℕ) (x : ComplexModel n) := max (v x) (b x + ε j)
  have hq (j : ℕ) : PlurisubharmonicOn (fun x => (q j x : EReal)) univ := by
    have hb' := locallyBoundedPsh_add_const hb (ε j)
    intro x hx
    by_cases h : x ∈ Ω
    · apply ((locallyBoundedPsh_max hu (IsLocallyBoundedPshOn.mono hb' le_top)).1 x h).congr
      filter_upwards [Ω.isOpen.mem_nhds h] with y hy
      simp only [q, hin hy]
    · have hx' : v x < b x + ε j := by rw [hout x h]; exact lt_add_of_pos_right _ (hε j)
      apply (hb'.1 x hx).congr
      filter_upwards [(isOpen_lt hvc (hbc.add continuous_const)).mem_nhds hx'] with y hy
      exact congrArg (fun a : ℝ => (a : EReal)) (max_eq_right (le_of_lt hy)).symm
  have hqa (x : ComplexModel n) : Antitone (fun j => (q j x : EReal)) := by
    intro i j hij
    exact EReal.coe_le_coe_iff.mpr (max_le_max_left _ (add_le_add_right (hanti hij) _))
  have he (x : ComplexModel n) : (⨅ j, (q j x : EReal)) = (v x : EReal) := by
    apply iInf_eq_of_tendsto (hqa x)
    apply EReal.tendsto_coe.mpr
    have ht := (tendsto_const_nhds (x := v x)).max
      ((tendsto_const_nhds (x := b x)).add hlim)
    simpa only [q, add_zero, max_eq_left (hle x)] using ht
  refine ⟨?_, ?_⟩
  · change PlurisubharmonicOn (fun y => (v y : EReal)) univ
    simpa only [he] using DiscPshOn.plurisubharmonicOn_iInf_of_antitone isOpen_univ
      (fun j => (hq j).discPshOn) (fun x _ => hqa x)
  · intro x _
    let V : Opens (ComplexModel n) :=
      ⟨{y | |v y| < |v x| + 1}, isOpen_lt hvc.abs continuous_const⟩
    exact ⟨V, lt_add_one |v x|, le_top, |v x| + 1, fun _ hy => le_of_lt hy⟩

/-- Every bounded solution admits a continuous PSH extension to the whole
ambient space. Its exterior values are given by one positive multiple of
the defining quadratic of the ball. -/
theorem BoundedSolution.exists_global_extension (hn : 0 < n) (h : BoundedSolution Λ u) :
    ∃ (A : ℝ) (v : ComplexModel n → ℝ), 0 < A ∧ Continuous v ∧
      IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) v ∧
      EqOn v u (complexUnitBall n) ∧ EqOn v 0 (sphere (0 : ComplexModel n) 1) ∧
      ∀ x ∉ complexUnitBall n, v x = A * (‖x‖ ^ 2 - 1) := by
  have hw := h.toWeak hn
  obtain ⟨A, hA, hlow, _⟩ := Weak.boundary_control hn hw.mem (hw.coeff_pos hn) hw.equation
  let b (x : ComplexModel n) := A * ballQuadratic n x
  let w := Weak.extension (fun x => (u x : EReal))
  let v (x : ComplexModel n) := max (w x) (b x)
  have hbc : Continuous b :=
    continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)
  have hvc : Continuous v := (hw.continuous hn).max hbc
  have hin : EqOn v u (complexUnitBall n) := by
    intro x hx
    have hb : b x ≤ u x := by simpa only [EReal.toReal_coe] using hlow x hx
    simp only [v, w, Weak.extension, indicator_of_mem hx, EReal.toReal_coe, max_eq_left hb]
  have hout (x : ComplexModel n) (hx : x ∉ complexUnitBall n) : v x = b x := by
    have hx' : 1 ≤ ‖x‖ := le_of_not_gt fun hlt => hx (mem_ball_zero_iff.mpr hlt)
    have hb : 0 ≤ b x := mul_nonneg hA.le (by unfold ballQuadratic; nlinarith)
    simp only [v, w, Weak.extension, indicator_of_notMem hx, max_eq_right hb]
  have hq : IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) (ballQuadratic n) := by
    change IsLocallyBoundedPshOn (⊤ : Opens (ComplexModel n)) (fun x => ‖x‖ ^ 2 - 1)
    simpa only [sub_eq_add_neg] using locallyBoundedPsh_add_const
      (isLocallyBoundedPshOn_of_isSmoothPshOn (isSmoothPshOn_norm_sq (⊤ : Opens (ComplexModel n))))
      (-1)
  have hp := locallyBoundedPsh_of_exterior_barrier h.equation.1
    (locallyBoundedPsh_const_mul hq hA) hbc hvc hin hout (fun _ => le_max_right _ _)
  refine ⟨A, v, hA, hvc, hp, hin, ?_, hout⟩
  intro x hx
  have he := mem_sphere_zero_iff_norm.mp hx
  have hx' : x ∉ complexUnitBall n := fun hlt => (mem_ball_zero_iff.mp hlt).ne he
  simp only [hout x hx', b, ballQuadratic, he, one_pow, sub_self, mul_zero, Pi.zero_apply]

end PDEWeak
