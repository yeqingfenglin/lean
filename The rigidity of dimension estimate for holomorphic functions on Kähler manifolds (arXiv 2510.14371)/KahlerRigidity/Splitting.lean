import KahlerRigidity.Coefficients
import KahlerRigidity.Jets
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Producing a nonconstant function of extremal order (Theorem 3.1)

The inputs from complex geometry are separated: a linear family of Taylor
coefficients on the non-Euclidean factor, the order estimate (Theorem 2.4),
and the polynomial expansion in the Euclidean variables (Theorem 2.7).
The construction below needs neither an order estimate on the product nor
any a priori control of the growth of the coefficients.
-/

noncomputable section

namespace KahlerRigidity

open MvPolynomial

variable {Y σ τ E : Type*} [PseudoMetricSpace Y] {d : ℕ}

/-- The set of admissible real growth exponents in Definition 2.2. -/
def exponents (p : Y) (f : Y → ℂ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖f y‖ ≤ M * (1 + dist p y) ^ t}

theorem HasGrowth.mem_exponents {p : Y} {f : Y → ℂ} (h : HasGrowth p d f) :
    (d : ℝ) ∈ exponents p f := by
  obtain ⟨M, hM, H⟩ := h
  exact ⟨Nat.cast_nonneg _, M, hM, fun y => by rw [Real.rpow_natCast]; exact H y⟩

variable {A : Subalgebra ℂ (Y → ℂ)} {p : Y}

/-- The order equals j when the first nonzero Taylor coefficient has weight j. -/
def HasOrder (T : (σ →₀ ℕ) → A →ₗ[ℂ] ℂ) (f : A) (j : ℕ) : Prop :=
  (∀ b, weight b < j → T b f = 0) ∧ ∃ b, weight b = j ∧ T b f ≠ 0

/-- Taylor coefficient formulation of the external multiplicity estimate (2.1). -/
def OrderBound (p : Y) (T : (σ →₀ ℕ) → A →ₗ[ℂ] ℂ) : Prop :=
  ∀ f : A, f ≠ 0 → ∀ t ∈ exponents p f.val, ∃ b, (weight b : ℝ) ≤ t ∧ T b f ≠ 0

/-- The final squeeze in Step 5, including the real infimum in Definition 2.2. -/
theorem extremal_of_lower_vanishing {T : (σ →₀ ℕ) → A →ₗ[ℂ] ℂ}
    (hT : OrderBound p T) (f : A) (hf : f ≠ 0) (hg : HasGrowth p d f.val)
    (hv : ∀ b, weight b < d → T b f = 0) :
    HasOrder T f d ∧ sInf (exponents p f.val) = (d : ℝ) := by
  have hmin : IsLeast (exponents p f.val) (d : ℝ) := by
    refine ⟨hg.mem_exponents, ?_⟩
    intro t ht
    obtain ⟨b, hb, hb'⟩ := hT f hf t ht
    have h : d ≤ weight b := le_of_not_gt (fun h => hb' (hv b h))
    exact (Nat.cast_le.mpr h).trans hb
  refine ⟨⟨hv, ?_⟩, hmin.csInf_eq⟩
  obtain ⟨b, hb, hb'⟩ := hT f hf d hg.mem_exponents
  exact ⟨b, le_antisymm (Nat.cast_le.mp hb) (le_of_not_gt (fun h => hb' (hv b h))), hb'⟩

variable [AddCommGroup E] [Module ℂ E] [Fintype τ]

/-- Coefficient functions are holomorphic by interpolation in the Euclidean
variables. The linearity here is in the original unexpanded function. -/
def coefficientMap (P : E →ₗ[ℂ] Y → MvPolynomial τ ℂ)
    (hdeg : ∀ f y, (P f y).totalDegree ≤ d)
    (hhol : ∀ f (z : τ → ℂ), (fun y => eval z (P f y)) ∈ A) (a : τ →₀ ℕ) :
    E →ₗ[ℂ] A where
  toFun f := ⟨fun y => coeff a (P f y),
    coeff_mem_of_eval_mem A.toSubmodule (P f) (hdeg f) (hhol f) a⟩
  map_add' f g := by
    apply Subtype.ext
    funext y
    exact show coeff a (P (f + g) y) = coeff a (P f y) + coeff a (P g y) by
      rw [map_add, Pi.add_apply, coeff_add]
  map_smul' c f := by
    apply Subtype.ext
    funext y
    exact show coeff a (P (c • f) y) = c • coeff a (P f y) by
      rw [map_smul, Pi.smul_apply, coeff_smul]

/-- Theorem 3.1 up to the invocation of the geometric splitting theorem.
The joint growth estimate, not coefficient bounds, is part of the input. -/
theorem exists_extremal_coefficient [Fintype σ] (hd : 1 ≤ d)
    {T : (σ →₀ ℕ) → A →ₗ[ℂ] ℂ} (hT : OrderBound p T)
    (P : E →ₗ[ℂ] Y → MvPolynomial τ ℂ) (hinj : Function.Injective P)
    (hdeg : ∀ f y, (P f y).totalDegree ≤ d)
    (hhol : ∀ f (z : τ → ℂ), (fun y => eval z (P f y)) ∈ A)
    (hbound : ∀ f, ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : Y) (z : τ → ℂ),
      ‖eval z (P f y)‖ ≤ M * (1 + dist p y + ‖z‖)^d)
    (hdim : splitThreshold (Fintype.card σ + Fintype.card τ) (Fintype.card τ) d <
      Module.finrank ℂ E) :
    ∃ (f : E) (a : τ →₀ ℕ), weight a < d ∧
      let g := coefficientMap P hdeg hhol a f
      g ≠ 0 ∧ HasGrowth p (d - weight a) g.val ∧ HasOrder T g (d - weight a) ∧
        sInf (exponents p g.val) = ((d - weight a : ℕ) : ℝ) := by
  let J (b : σ →₀ ℕ) (a : τ →₀ ℕ) := (T b).comp (coefficientMap P hdeg hhol a)
  obtain ⟨f, hf, hlower, hpure⟩ := exists_vanishing_jet hd J hdim
  have hnonzero : P f ≠ 0 := fun h => hf (hinj (h.trans (map_zero P).symm))
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hnonzero
  obtain ⟨a, ha⟩ := (support_nonempty.mpr (show P f y ≠ 0 from hy))
  have hle : weight a ≤ d := (le_totalDegree ha).trans (hdeg f y)
  let g := coefficientMap P hdeg hhol a f
  have hg : g ≠ 0 := by
    intro h
    exact (mem_support_iff.mp ha) (congrFun (congrArg Subtype.val h) y)
  have hgrowth : HasGrowth p (d - weight a) g.val :=
    coefficient_growth p (P f) (hdeg f) (hbound f) a hle
  have hv (b : σ →₀ ℕ) (hb : weight b < d - weight a) : T b g = 0 :=
    hlower b a (by omega)
  obtain ⟨hord, hdeg'⟩ := extremal_of_lower_vanishing hT g hg hgrowth hv
  refine ⟨f, a, ?_, hg, hgrowth, hord, hdeg'⟩
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := hord.2
  have hz : b = 0 := (Finsupp.degree_eq_zero_iff b).mp (show weight b = 0 by omega)
  subst b
  exact hb' (hpure a (by omega))

end KahlerRigidity

