import KahlerRigidity.UniformEulerGap
import KahlerRigidity.UniformEulerPositive
import KahlerRigidity.UniformEulerCombine

/-!
# A filtered approximation with a pointwise rate

The projected family preserves the real growth filtration exactly and
remains close to the degree operator on the moving balls. Its difference
from the original family decays at a common power on all fixed evaluations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

/-- The analytic input after shrinking the testing balls to half radius. -/
def Approximate (S : GrowthSplitting A p d) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ U : ℝ → Module.End ℂ (X → ℂ),
    ∀ᶠ R in atTop, Rule A p d (U R) ∧ (∀ f ∈ growthSpace A p d, U R f ∈ A) ∧
      ∀ a ∈ S.degrees, ∀ f ∈ S.space a,
        maxModulus p (U R f - (a:ℂ) • f) R ≤ η * maxModulus p f R

variable [ProperSpace X] {S : GrowthSplitting A p d}

theorem approximate_filtered (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ f ∈ A, Continuous f)
    (hl : ∀ {F : ℕ → X → ℂ} {g : X → ℂ}, (∀ i, F i ∈ A) →
      TendstoLocallyUniformlyOn F g atTop univ → g ∈ A)
    (hap : Approximate S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : ℝ → filtered A p d) (U : ℝ → Module.End ℂ (X → ℂ)) (δ : ℝ),
      0 < δ ∧ (∀ᶠ R in atTop, Rule A p d (U R)) ∧
      (∀ᶠ R in atTop, ∀ a ∈ S.degrees, ∀ f ∈ S.space a,
        maxModulus p ((T R).val f - (a:ℂ) • f) R ≤ ε * maxModulus p f R) ∧
      ∀ f ∈ growthSpace A p d, ∀ x, Tendsto
        (fun R => ((R^δ : ℝ) : ℂ) * ((T R).val f x - U R f x)) atTop (𝓝 0) := by
  classical
  have hex (a : ℝ) (ha : a ∈ S.degrees) : ∃ P C σ T, Gap A p a P C σ T := by
    obtain ⟨P,C,σ,T,hC,hσ,hT,hm,hf,hb⟩ := real_projection_estimate hg ht hc hl p (S.nonneg a ha)
    exact ⟨P,C,σ,T,hC,hσ,hT,hm,hf,hb⟩
  choose! P C σ r gap using hex
  obtain ⟨δ,hδ,hg'⟩ := tiny S.degrees σ
  obtain ⟨η,hη,hη'⟩ := tiny S.degrees (fun a => ε/(1 + C a))
  obtain ⟨U,hU⟩ := hap η hη
  let T : ℝ → filtered A p d := fun R => ⟨combine S P (U R),combine_mem S P
    (fun a ha => (gap a ha).mem) _⟩
  refine ⟨T,U,δ,hδ,hU.mono (fun _ h => h.1),?_,?_⟩
  · have hb : ∀ᶠ R : ℝ in atTop, ∀ a ∈ S.degrees, r a ≤ R :=
      (eventually_all_finset S.degrees).mpr fun a _ => eventually_ge_atTop (r a)
    filter_upwards [hU,hb,eventually_gt_atTop (0:ℝ)] with R hu hr hR
    intro a ha f hf
    change maxModulus p (combine S P (U R) f - (a:ℂ) • f) R ≤ _
    rw [combine_apply S P _ ha hf]
    have hA := S.le _ ha hf
    have hG := gap a ha
    have hc' := hG.cost
    have hv : 0 < 1+C a := by positivity
    have he : (1+C a) * η ≤ ε :=
      ((mul_comm _ _).trans_lt ((lt_div_iff₀ hv).mp (hη' _ ha (div_pos hε hv)))).le
    refine (hG.near hc (S.space_le_realGrowth ha hf) (hu.2.1 f hA) (hr a ha)).trans ?_
    apply (mul_le_mul_of_nonneg_left (hu.2.2 a ha f hf) hv.le).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right he (modulus_nonneg p (hc _ hA.1) hR)
  · intro f hf x
    refine combine_tendsto S P (U := U) (w := fun R => ((R^δ : ℝ) : ℂ)) ?_ hf x
    intro a ha g hg x
    refine (gap a ha).point (ht p) hc (S.nonneg _ ha) (S.space_le_realGrowth ha hg)
      hη (hg' a ha (gap a ha).gain) ?_ x
    exact hU.mono fun R h => ⟨h.2.1 g (S.le _ ha hg),h.2.2 a ha g hg⟩

end KahlerRigidity.UniformEuler
