import CheegerColding.SphereMass

/-!
# Combining integral bounds on a common set

The inequalities retain a factor of the measure on the right. This
allows sums, rescaling and comparison without dividing by a possibly
very small volume.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {a b c : ℝ} {f g : X → ℝ}

structure MeanBound (μ : Measure X) (S : Set X) (f : X → ℝ) (c : ℝ) : Prop where
  integrable : IntegrableOn f S μ
  le : (∫ x in S, f x ∂μ) ≤ c * μ.real S

theorem MeanBound.const (hS : μ S ≠ ⊤) (a : ℝ) : MeanBound μ S (fun _ => a) a :=
  ⟨integrableOn_const hS,by rw [setIntegral_const,smul_eq_mul,mul_comm]⟩

theorem MeanBound.add (hf : MeanBound μ S f a) (hg : MeanBound μ S g b) :
    MeanBound μ S (fun x => f x + g x) (a+b) := by
  refine ⟨hf.integrable.add hg.integrable,?_⟩
  rw [integral_add hf.integrable hg.integrable,add_mul]
  exact add_le_add hf.le hg.le

theorem MeanBound.mul (hf : MeanBound μ S f a) (hc : 0 ≤ c) :
    MeanBound μ S (fun x => c*f x) (c*a) := by
  refine ⟨hf.integrable.const_mul _,?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hf.le hc

theorem MeanBound.mono (hf : MeanBound μ S f a) (hS : MeasurableSet S)
    (hg : IntegrableOn g S μ) (h : ∀ x ∈ S, g x ≤ f x) : MeanBound μ S g a :=
  ⟨hg,(integral_mono_ae hg hf.integrable ((ae_restrict_mem hS).mono h)).trans hf.le⟩

theorem MeanBound.weaken (hf : MeanBound μ S f a) (h : a ≤ b) : MeanBound μ S f b :=
  ⟨hf.integrable,hf.le.trans (mul_le_mul_of_nonneg_right h measureReal_nonneg)⟩

theorem MeanBound.sum {ι : Type*} [Fintype ι] {F : ι → X → ℝ}
    (h : ∀ i, MeanBound μ S (F i) a) :
    MeanBound μ S (fun x => ∑ i, F i x) (Fintype.card ι * a) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).integrable),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
  exact (Finset.sum_le_sum fun i _ => (h i).le).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc])

theorem integrable_ball_of_continuous {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {F : Y → ℝ} (h : Continuous F) (o : Y) (r : ℝ) : IntegrableOn F (ball o r) ν :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

end CheegerColding
