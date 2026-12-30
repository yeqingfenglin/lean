import Applications.RadialFrequencyConvex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Forcing the Euler defect to be small by convexity

The height and the allowed errors are proportional to a common
normalization that is allowed to vanish. In the contradiction argument
we divide by the positive observed defect.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

def density (β t : ℝ) := t^(-β)/t

theorem density_pos {t : ℝ} (ht : 0 < t) (β : ℝ) : 0 < density β t := by
  unfold density
  positivity

theorem density_anti {β : ℝ} (hβ : 0 ≤ β) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    density β t ≤ density β s := by
  unfold density
  exact (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs hst (neg_nonpos.mpr hβ))
    (hs.trans_le hst).le).trans (div_le_div_of_nonneg_left (by positivity) hs hst)

structure Slab (β C ε : ℝ) where
  a : ℝ
  b : ℝ
  η : ℝ
  positive : 0 < a
  left : a < 1
  right : 2 < b
  error : 0 < η
  bound : ∀ (A B : ℝ → ℝ) (N F : ℝ), 0 ≤ N →
    (∀ t ∈ Icc a b, 0 ≤ A t) → A a ≤ C*N → A b ≤ C*N →
    (∀ t ∈ Icc a b, ∃ e e' V : ℝ, HasDerivAt A (B t/t + density β t * e) t ∧
      HasDerivAt B (density β t * (V + e')) t ∧
      |e| ≤ η*N ∧ |e'| ≤ η*N ∧ 0 ≤ V ∧ (t ∈ Icc 1 2 → 4*F ≤ V)) →
    F ≤ ε*N

theorem slab_nonempty {β C ε : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) (hε : 0 < ε) :
    Nonempty (Slab β C ε) := by
  obtain ⟨a,b,η,ha,h₁,h₂,hη,h⟩ := choose_slab (u:=1) (v:=2)
    one_pos (by norm_num) (mul_pos (density_pos (t:=2) (by norm_num) β) hε) hC
  have hd := density_pos ha β
  refine ⟨⟨a,b,η / density β a,ha,h₁,h₂,div_pos hη hd,?_⟩⟩
  intro A B N F hN hA hl hr hb
  by_contra! hn
  let M := F / ε
  have hNM : N ≤ M := (le_div_iff₀ hε).mpr (by linarith)
  have hM : 0 < M := div_pos (lt_of_le_of_lt (by positivity) hn) hε
  have hF : F = ε*M := (mul_div_cancel₀ _ hε.ne').symm
  refine h (fun t => A t/M) (fun t => B t/M)
    (fun t ht => div_nonneg (hA t ht) hM.le)
    ((div_le_iff₀ hM).mpr (hl.trans (mul_le_mul_of_nonneg_left hNM hC)))
    ((div_le_iff₀ hM).mpr (hr.trans (mul_le_mul_of_nonneg_left hNM hC))) ?_
  intro t ht
  obtain ⟨e,e',V,dA,dB,he,he',hv,hv'⟩ := hb _ ht
  have ht' := ha.trans_le ht.1
  have hdt := density_pos ht' β
  have hh {z : ℝ} (hz : |z| ≤ η / density β a * N) :
      |density β t * z / M| ≤ η := by
    rw [abs_div,abs_of_pos hM,abs_mul,abs_of_pos hdt,div_le_iff₀ hM]
    calc
      _ ≤ density β a * (η / density β a * M) := by
        exact mul_le_mul (density_anti hβ ha ht.1)
          (hz.trans (mul_le_mul_of_nonneg_left hNM (by positivity))) (abs_nonneg _) hd.le
      _ = _ := by field_simp
  refine ⟨_,_,dA.div_const M,dB.div_const M,?_,?_,?_⟩
  · convert! hh he using 2
    ring
  · have hnn : 0 ≤ density β t * V / M := by positivity
    rw [mul_add,add_div]
    linarith only [(abs_le.mp (hh he')).1,hnn]
  intro ht''
  have hlow : density β 2 * ε ≤ density β t * V / M := by
    rw [le_div_iff₀ hM,mul_assoc,←hF]
    have hf : 0 < F := lt_of_le_of_lt (by positivity) hn
    exact mul_le_mul (density_anti hβ ht' ht''.2)
      (by linarith only [hf,hv' ht'']) hf.le hdt.le
  rw [mul_add,add_div]
  linarith only [(abs_le.mp (hh he')).1,hlow]

end CheegerColding.RadialFrequency
