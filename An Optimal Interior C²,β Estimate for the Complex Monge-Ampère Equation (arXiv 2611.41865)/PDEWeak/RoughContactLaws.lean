import PDEWeak.RoughContactRoot
import PDEWeak.RoughMixed

/-!
# Green identities and comparison for the fixed-scale contact estimate

The canonical representative agrees almost everywhere with the original
root. Comparison uses its upper semicontinuous power, while the mixed
trace inequality comes from the original Bedford–Taylor solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Filter MeasureTheory Metric Set InteriorCMA InteriorCMA.Density
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.RoughContact

variable {n : ℕ} {o : ComplexModel n} {u f : ComplexModel n → ℝ}
  {α K m L I : ℝ}
local notation "X" => ComplexModel n

theorem laws_unit (hu : Continuous u) (hn : 2 ≤ n) (hα : 0 < α) (hm : 0 < m)
    (hL : 0 ≤ L) (hs : BTSolution (interiorBall o) u f)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hflo : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (hi : (∫ z in ball o 2, root f z) ≤ I) :
    GreenLaws o u (representative o (root f) L) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨data,he⟩ := density_root_data hf hs.nonnegative hflo hL hl
  have hmix := hs.mixed_data hn (grad.one hα) data
  have hrep : BTSolution (interiorBall o) u (fun z => representative o (root f) L z ^ n) :=
    hs.congr_ae (EventuallyEq.symm he)
  have hsub : ball o 1 ⊆ ball o 2 := ball_subset_ball (by norm_num)
  have hc := fun z (hz : z ∈ ball o 1) => data.usc_pow hm.le (hsub hz)
  have hin : ChartInput o u (representative o (root f) L) :=
    ⟨hrep.strictComparison (by omega) hu.continuousOn hsub hc,
      fun t ht ht' z hz => hmix t ht z (interior_inclusion hz ht')⟩
  apply (hin.toAnalyticInput grad hα).toLaws hu (psh_submean_every_ball hs.equation.1.1)
    grad hα hc
  intro t ht ht' z hz
  exact hm.le.trans ((root_unit data hm hi).lower t ht ht' z hz).1

theorem laws_scaled {a : ℝ} {p : X} (hu : Continuous u) (hn : 2 ≤ n)
    (hα : 0 < α) (hm : 0 < m) (hL : 0 ≤ L) (hs : BTSolution (interiorBall o) u f)
    (grad : GradientBound u (ball o 2) α K) (hf : IntegrableOn f (ball o 2) volume)
    (hflo : ∀ᵐ z ∂volume.restrict (ball o 2), m ≤ root f z)
    (hl : Lower o (root f) L) (hi : (∫ z in ball o 2, root f z) ≤ I)
    (ha : 0 < a) (ha' : a ≤ 1/2) (hp : p ∈ ball o 1) :
    GreenLaws (0 : X) (zoom p a u) (pull p a (representative o (root f) L)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨data,he⟩ := density_root_data hf hs.nonnegative hflo hL hl
  have hmix := hs.mixed_data hn (grad.one hα) data
  have hp' : p ∈ ball o (2-2*a) := ball_subset_ball (by linarith) hp
  have hin := hs.chart (by omega) hu.continuousOn he (fun _ hz => data.usc_pow hm.le hz)
    hmix ha hp'
  exact data.chart hm hi ha hp' hu (psh_submean_every_ball hs.equation.1.1) grad hα
    (hin.toAnalyticInput (grad.chart ha hp') hα)

end PDEWeak.RoughContact
