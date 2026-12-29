import CheegerColding.Rescaling
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Metric hypotheses for the dimension rigidity application

The definitions agree with the approximation conventions of
`KahlerRigidity.CheegerColding.Diagonal`, `MovingLimit` and `Splitting`.
All scales divide the source distances.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

variable {X Z Y : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y]
    {p : X} {o q : Z} {y : Y}

/-- A pointed approximation to radius `R`, with target distances divided by
`r`. The radius estimate for a preimage avoids any assumption on the map
outside the ball under consideration. -/
structure BallApprox (y : Y) (f : Y → X) (r R ε : ℝ) : Prop where
  distortion : ∀ a b, dist a y ≤ R → dist b y ≤ R →
    |dist (f a) (f b) / r - dist a b| ≤ ε
  dense : ∀ x, dist x (f y) / r ≤ R →
    ∃ a, dist a y ≤ dist x (f y) / r + ε ∧ dist x (f a) / r ≤ ε

/-- Arbitrarily good approximations to a pointed limit along unbounded scales. -/
def AtInfinity (p : X) (o : Z) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ L : ℝ,
    ∃ (r : ℝ) (f : Z → X), 0 < r ∧ L < r ∧ f o = p ∧ BallApprox o f r R ε

/-- Arbitrarily good approximations to a pointed tangent along scales
converging to zero. No uniqueness of the tangent is assumed. -/
def TangentAt (q : Z) (y : Y) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ l : ℝ, 0 < l →
    ∃ (s : ℝ) (g : Y → Z), 0 < s ∧ s < l ∧ g y = q ∧ BallApprox y g s R ε

/-- Arbitrarily large approximate models with controlled drift at each precision. -/
def MovingLimit (p : X) (y : Y) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ,
    ∃ (r : ℝ) (f : Y → X), 0 < r ∧ L < r ∧
      dist p (f y) ≤ C * r ∧ BallApprox y f r R ε

abbrev Flat (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev Model (k : ℕ) (Y : Type) := WithLp 2 (Flat k × Y)

/-- Only splitting of a residual line in a Euclidean product limit is
needed. The isometry of the residual factor is pointed at the line origin. -/
def SplitsResidualLines (p : X) : Prop :=
  ∀ (k : ℕ) (T : Type) [MetricSpace T] [ProperSpace T] (o : T),
    MovingLimit p (WithLp.toLp 2 ((0 : Flat k), o)) →
    ∀ l : ℝ → T, Isometry l → l 0 = o →
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (y : Y)
        (e : T ≃ᵢ WithLp 2 (ℝ × Y)), e o = WithLp.toLp 2 (0,y)

/-- The alternative regular-point input used in the original proof. It only
describes tangents when they exist. Existence is supplied by compactness. -/
def HasRegularPointAtInfinity (p : X) : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [ProperSpace Z] (o : Z), AtInfinity p o →
    ∃ q : Z, ∀ (Y : Type) [MetricSpace Y] [ProperSpace Y] (y : Y), TangentAt q y →
      ∃ (k : ℕ) (e : Y ≃ᵢ Flat k), e y = 0

theorem BallApprox.mono {f : Y → X} {r R R' ε ε' : ℝ} (h : BallApprox y f r R ε)
    (hR : R' ≤ R) (hε : ε ≤ ε') : BallApprox y f r R' ε' := by
  refine ⟨fun a b ha hb => (h.distortion a b (ha.trans hR) (hb.trans hR)).trans hε, ?_⟩
  intro x hx
  obtain ⟨a,ha,he⟩ := h.dense x (hx.trans hR)
  exact ⟨a,ha.trans (by gcongr),he.trans hε⟩

theorem AtInfinity.moving (h : AtInfinity p o) : MovingLimit p o := by
  intro R hR ε hε
  refine ⟨1,zero_lt_one,fun L => ?_⟩
  obtain ⟨r,f,hr,hl,hp,hf⟩ := h R hR ε hε L
  exact ⟨r,f,hr,hl,by simpa [hp] using hr.le,hf⟩

theorem MovingLimit.isometry (h : MovingLimit p o) (E : Z ≃ᵢ Y) (he : E o = y) :
    MovingLimit p y := by
  subst y
  intro R hR ε hε
  obtain ⟨C,hC,ha⟩ := h R hR ε hε
  refine ⟨C,hC,fun L => ?_⟩
  obtain ⟨r,f,hr,hL,hp,hf⟩ := ha L
  refine ⟨r,f ∘ E.symm,hr,hL,by simpa using hp,?_,?_⟩
  · intro a b ha hb
    have h₁ : dist (E.symm a) o ≤ R := by rw [← E.dist_eq, E.apply_symm_apply]; exact ha
    have h₂ : dist (E.symm b) o ≤ R := by rw [← E.dist_eq, E.apply_symm_apply]; exact hb
    simpa only [Function.comp_apply,E.symm.dist_eq] using hf.distortion _ _ h₁ h₂
  · intro x hx
    simp only [Function.comp_apply, IsometryEquiv.symm_apply_apply] at hx ⊢
    obtain ⟨a,h₁,h₂⟩ := hf.dense x hx
    exact ⟨E a,by rw [E.dist_eq]; exact h₁,by simpa using h₂⟩

end CheegerColding.BlowDown
