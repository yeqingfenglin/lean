import HessianEstimates.Classical
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The mean field functional

The measures and integrals are the actual Euclidean ones. The proof of
Lemma 4.1 uses Jensen's inequality for a fractional power. The entropy
identity is proved directly from (1.6), without a variational duality
assumption.
-/

noncomputable section
namespace HessianEstimates.Classical
open MeasureTheory Set
open scoped ENNReal

variable {n k : ℕ} {Ω : Set (Space n)} {u : Space n → ℝ} {γ γ₁ γ₂ : ℝ}

def partition (Ω : Set (Space n)) (u : Space n → ℝ) (γ : ℝ) :=
  ∫ x in Ω, Real.exp (-γ * u x)

def energy (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) :=
  ∫ x in Ω, -u x * S k u x

/-- Formula (1.5). -/
def G (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) (γ : ℝ) :=
  Real.log (partition Ω u γ / volume.real Ω) / γ - energy Ω k u / ((k : ℝ) + 1)

def density (Ω : Set (Space n)) (u : Space n → ℝ) (γ : ℝ) (x : Space n) :=
  Real.exp (-γ * u x) / partition Ω u γ

/-- Equation (1.6) as an almost-everywhere equality. -/
def MeanField (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) (γ : ℝ) : Prop :=
  S k u =ᵐ[volume.restrict Ω] density Ω u γ

def entropy (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) :=
  ∫ x in Ω, Real.log (S k u x) * S k u x

/-- Free energy at the measure with density Sₖ[u]. -/
def freeEnergy (Ω : Set (Space n)) (k : ℕ) (u : Space n → ℝ) (γ : ℝ) :=
  (k : ℝ) / ((k : ℝ) + 1) * energy Ω k u - entropy Ω k u / γ

theorem exp_integrable (hb : Bornology.IsBounded Ω) (hu : ContinuousOn u (closure Ω)) (γ : ℝ) :
    IntegrableOn (fun x => Real.exp (-γ * u x)) Ω := by
  apply IntegrableOn.mono_set _ subset_closure
  exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu)).integrableOn_compact hb.isCompact_closure

theorem partition_pos (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0)
    (hu : ContinuousOn u (closure Ω)) (γ : ℝ) : 0 < partition Ω u γ := by
  let _ : NeZero (volume.restrict Ω) := ⟨by
    intro h
    apply hv
    rw [← Measure.restrict_apply_univ, h]
    rfl⟩
  exact integral_exp_pos (exp_integrable hb hu γ).integrable

/-- Lemma 4.1. The energy term is independent of γ, so the proof only
requires continuity up to the boundary on a bounded set of positive volume. -/
theorem G_mono (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0)
    (hu : ContinuousOn u (closure Ω)) (k : ℕ) (h₁ : 0 < γ₁) (h₂ : γ₁ < γ₂) :
    G Ω k u γ₁ ≤ G Ω k u γ₂ := by
  have hg := h₁.trans h₂
  have ht : 0 < γ₁ / γ₂ := div_pos h₁ hg
  have ht' := (div_lt_one hg).mpr h₂
  have he : (fun x => Real.exp (-γ₂ * u x) ^ (γ₁ / γ₂)) =
      fun x => Real.exp (-γ₁ * u x) := by
    funext x
    rw [← Real.exp_mul, show -γ₂ * u x * (γ₁ / γ₂) = -γ₁ * u x by field_simp]
  have hi : IntegrableOn ((fun y : ℝ => y ^ (γ₁ / γ₂)) ∘
      fun x => Real.exp (-γ₂ * u x)) Ω := by
    rw [Function.comp_def, he]
    exact exp_integrable hb hu _
  have hj := (Real.concaveOn_rpow ht.le ht'.le).le_map_set_average
    (Real.continuous_rpow_const ht.le).continuousOn isClosed_Ici hv hb.measure_lt_top.ne
    (ae_of_all _ (fun x => (Real.exp_pos (-γ₂ * u x)).le))
    (exp_integrable hb hu γ₂) hi
  have hav : partition Ω u γ₁ / volume.real Ω ≤ (partition Ω u γ₂ / volume.real Ω) ^ (γ₁ / γ₂) := by
    rw [he] at hj
    simpa only [partition, setAverage_eq, smul_eq_mul, div_eq_inv_mul] using hj
  have hv' : 0 < volume.real Ω := ENNReal.toReal_pos hv hb.measure_lt_top.ne
  have hl := Real.log_le_log (div_pos (partition_pos hb hv hu γ₁) hv') hav
  rw [Real.log_rpow (div_pos (partition_pos hb hv hu γ₂) hv')] at hl
  unfold G
  apply sub_le_sub _ le_rfl
  rw [div_le_iff₀ h₁]
  exact hl.trans_eq (by ring)

theorem density_integral (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0)
    (hu : ContinuousOn u (closure Ω)) (γ : ℝ) :
    (∫ x in Ω, density Ω u γ x) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (partition_pos hb hv hu γ).ne'

/-- The total k-Hessian mass of every solution of (1.6) equals one. -/
theorem MeanField.unit_mass (h : MeanField Ω k u γ)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : ContinuousOn u (closure Ω)) :
    (∫ x in Ω, S k u x) = 1 :=
  (integral_congr_ae h).trans (density_integral hb hv hu γ)

theorem Regular.energy_integrable (hu : Regular Ω k u) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) : IntegrableOn (fun x => -u x * S k u x) Ω :=
  IntegrableOn.continuousOn_mul_of_subset hu.continuous.neg hu.integrable
    hb.isCompact_closure hΩ.measurableSet subset_closure

theorem MeanField.entropy_identity (h : MeanField Ω k u γ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : Regular Ω k u) :
    IntegrableOn (fun x => Real.log (S k u x) * S k u x) Ω ∧
    entropy Ω k u = γ * energy Ω k u - Real.log (partition Ω u γ) := by
  have he : (fun x => Real.log (S k u x) * S k u x) =ᵐ[volume.restrict Ω]
      fun x => γ * (-u x * S k u x) - Real.log (partition Ω u γ) * S k u x := by
    filter_upwards [h] with x hx
    rw [hx, density, Real.log_div (Real.exp_pos _).ne' (partition_pos hb hv hu.continuous γ).ne',
      Real.log_exp]
    ring
  have h1 := (hu.energy_integrable hΩ hb).integrable.const_mul γ
  have h2 := hu.integrable.integrable.const_mul (Real.log (partition Ω u γ))
  refine ⟨(h1.sub h2).congr he.symm, ?_⟩
  unfold entropy energy
  rw [integral_congr_ae he, integral_sub h1 h2, integral_const_mul, integral_const_mul,
    h.unit_mass hb hv hu.continuous, mul_one]

/-- The solution identity (4.3), including the sign of the volume term. -/
theorem MeanField.functional_identity (h : MeanField Ω k u γ) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hv : volume Ω ≠ 0) (hu : Regular Ω k u) (hg : 0 < γ) :
    G Ω k u γ = freeEnergy Ω k u γ - Real.log (volume.real Ω) / γ := by
  have hv' : 0 < volume.real Ω := ENNReal.toReal_pos hv hb.measure_lt_top.ne
  unfold G freeEnergy
  rw [(h.entropy_identity hΩ hb hv hu).2,
    Real.log_div (partition_pos hb hv hu.continuous γ).ne' hv'.ne']
  field_simp
  ring

end HessianEstimates.Classical

