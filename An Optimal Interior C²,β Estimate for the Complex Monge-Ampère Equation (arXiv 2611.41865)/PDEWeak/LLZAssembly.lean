import PDEWeak.LLZAssemblyCharts
import PDEWeak.LLZAssemblyPowers
import PDEWeak.LLZPrepare
import PDEWeak.LLZLocalization
import PDEWeak.LLZApplication

/-!
# Building the comparison models from the local Calabi estimate

Choose one gradient exponent for all charts and all radii, depending
on the polynomial exponent of the Calabi estimate. The original C¹
bound controls the coefficients of the normalized comparison problem.
Its large affine part is subtracted after localization, before invoking
the Poisson estimates.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak
open LLZAssembly
variable {n : ℕ}
local notation "X" => ComplexModel n

/-- The only derivative estimate needed here for solutions of the
constant determinant equation is the stated local Calabi bound. -/
theorem llz_approximation_of_calabi (o : X) (hn : 2 ≤ n) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (cal : LLZCalabi n) : LLZApproximation o β := by
  obtain ⟨σ,hσ,hσ1,hσβ,hσn,hscale⟩ := calabi_scale hβ hβ1 cal
  have hγ : 0 < 1-σ := by linarith
  intro η hη hη1 D m M L U hD hm hL hU
  obtain ⟨G,hG,hgrad⟩ := llz_gradient o hn hη hη1 hβ hβ1 hγ (by linarith) hD hm M hL
  have hM : 0 < max 1 M := one_pos.trans_le (le_max_left _ _)
  obtain ⟨P,ρ,hP,hρ,_,hprepare⟩ := llz_prepare hn hm hβ hβ1 hM hL hG hU hσ hσ1
  obtain ⟨T,δ,hT,hδ,hδ1,hlocal⟩ := llz_localization hn hm M hP hβ hβ1 hσ hσn
  obtain ⟨A,hA,hcal⟩ := hscale T hT
  let K := max (T+G) A
  have ha : A ≤ K := le_max_right _ _
  have hg : T+G ≤ K := le_max_left _ _
  have ht : T ≤ K := (le_add_of_nonneg_right hG.le).trans hg
  refine ⟨K,min (1/16) (min ρ δ),hA.trans ha,by positivity,?_⟩
  intro u f hs hu hgu hf hh p hp r hr hrR
  obtain ⟨hr16,hr'⟩ := le_min_iff.mp hrR
  obtain ⟨hrρ,hrδ⟩ := le_min_iff.mp hr'
  have hr1 := hrδ.trans hδ1
  obtain ⟨hs',hg',hu',hf',hh'⟩ := normalize hp hr hr16 hs hu (hgrad u f hs hgu hf hh) hf hh
  have hprep := hprepare r hr hrρ _ _ hs' hg' hu'
    (fun z hz => ⟨(hf' z hz).1,(hf' z hz).2.trans (le_max_right _ _)⟩) hh'
  obtain ⟨hmin,hmax⟩ := hf' 0 (mem_ball_self (by norm_num))
  have hc : ContinuousOn (zoom p r u) (ball 0 2) :=
    fun z hz => (hg'.diff z hz).continuousAt.continuousWithinAt
  obtain ⟨v,hv,he,hcmp,htrace⟩ := hlocal r hr hrδ _ _ hs' hc
    (density_upper hβ hh') hmin hmax hprep
  obtain ⟨hosc,hzero⟩ := hcal r hr hr1 _ v hv he htrace
  have hlin := affine hβ hσ1 hσβ hG hT hr hr1 hg' hcmp
  have hAK := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ r^(-(β/64)))
  refine ⟨v,zoom p r u 0,fderiv ℝ (zoom p r u) 0,hv,?_,?_,?_,hzero.trans hAK⟩
  · exact fun z hz => (hcmp z hz).trans (mul_le_mul_of_nonneg_right ht (by positivity))
  · exact fun z hz => (hlin z hz).trans (mul_le_mul_of_nonneg_right hg (by positivity))
  exact fun z hz => (hosc z hz).trans (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))

end PDEWeak
