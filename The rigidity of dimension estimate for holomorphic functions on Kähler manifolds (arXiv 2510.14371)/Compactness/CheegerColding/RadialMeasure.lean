import CheegerColding.RadialImage
import CheegerColding.RicciTransport
import CheegerColding.BishopGromov

/-!
# Comparison of masses under radial contraction

A transport plan gives an inequality for the whole radial image of
a measurable set. A measurable superset is used to avoid any global
measurability assumption on projected sets.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT
open scoped Manifold ContDiff Bundle

def contractionFactor (n : ℕ) (k R t : ℝ) :=
  Real.exp (k*(1-t)*R)^(n-1) * (t^n)⁻¹

theorem contractionFactor_pos (n : ℕ) (k R : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < contractionFactor n k R t := by unfold contractionFactor; positivity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {n m : ℕ} {k : ℝ} {μ : Measure X}

/-- A measurable mass inequality on open balls. -/
def HasRadialComparison (n : ℕ) (k : ℝ) (μ : Measure X) : Prop :=
  ∀ p : X, ∀ {R t : ℝ}, 0 < R → 0 < t → t ≤ 1 → ∀ {A B : Set X},
    MeasurableSet A → MeasurableSet B → A ⊆ ball p R → radialImage p t A ⊆ B →
      μ A ≤ ENNReal.ofReal (contractionFactor n k R t) * μ B

theorem HasRadialComparison.smul (h : HasRadialComparison n k μ) (c : ℝ≥0∞) :
    HasRadialComparison n k (c • μ) := by
  intro p R t hR ht ht₁ A B hA hB ha hb
  simp only [Measure.smul_apply,smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right (h p hR ht ht₁ hA hB ha hb) c

theorem RicciModel.radial_comparison [BorelSpace X] (M : RicciModel m k X) :
    HasRadialComparison (m+1) k M.volume := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  intro p R t hR ht ht₁ A B hA hB ha hb
  obtain ⟨plan,hfst,hsnd,hgeo⟩ := measureContraction_sharp M.D (by omega)
    M.complete M.intrinsic M.nonneg hR
    (fun x _ => by simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul]
      using M.ricci x) hA ha ht ht₁
  have hmem : ∀ᵐ a ∂plan, a.1 ∈ A := by
    apply (ae_map_iff measurable_fst.aemeasurable hA).mp
    rw [hfst]
    exact ae_restrict_mem hA
  have him : (univ : Set (X × X)) ≤ᵐ[plan] Prod.snd ⁻¹' B := by
    filter_upwards [hmem,hgeo] with z hz hg _
    exact hb ⟨z.1,hz,hg⟩
  have heq : M.volume A = plan univ := by
    have h := congrArg (fun μ : Measure X => μ univ) hfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,volume] using h.symm
  have hbound := Measure.le_iff'.mp hsnd B
  rw [Measure.map_apply measurable_snd hB,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hB] at hbound
  rw [heq,contractionFactor,ENNReal.ofReal_mul (by positivity)]
  exact (measure_mono_ae him).trans (hbound.trans (mul_le_mul_right (measure_mono inter_subset_left) _))

end CheegerColding
