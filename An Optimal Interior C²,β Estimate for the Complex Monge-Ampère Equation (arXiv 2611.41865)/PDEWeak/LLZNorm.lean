import PDEWeak.HolderConclusion
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# The full real Hölder norms used in the interior estimates

The norm is the sum of the separate suprema and the highest-order
Hölder seminorm on the restricted function. All values are in the
extended nonnegative reals. A finite upper bound therefore implies
both boundedness and finiteness of the seminorm even on an open set.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
open Metric Set InteriorCMA
open scoped NNReal ENNReal
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

section Norms
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def supNormOn (g : E → F) (s : Set E) : ℝ≥0∞ :=
  ⨆ x : s, ‖g x‖ₑ

def holderSeminormOn (g : E → F) (s : Set E) (α : ℝ) : ℝ≥0∞ :=
  eHolderNorm α.toNNReal (s.domRestrict g)

variable [NormedSpace ℝ E]

def c0HolderNorm (f : E → ℝ) (s : Set E) (β : ℝ) : ℝ≥0∞ :=
  supNormOn f s + holderSeminormOn f s β

def c1HolderNorm (u : E → ℝ) (s : Set E) (α : ℝ) : ℝ≥0∞ :=
  supNormOn u s + supNormOn (fderiv ℝ u) s + holderSeminormOn (fderiv ℝ u) s α

def c2HolderNorm (u : E → ℝ) (s : Set E) (β : ℝ) : ℝ≥0∞ :=
  supNormOn u s + supNormOn (fderiv ℝ u) s +
    supNormOn (fderiv ℝ (fderiv ℝ u)) s + holderSeminormOn (fderiv ℝ (fderiv ℝ u)) s β

end Norms

section Bounds
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {g : E → F} {s : Set E} {α C : ℝ}

omit [NormedAddCommGroup E] in
theorem supNormOn_le_iff (hC : 0 ≤ C) :
    supNormOn g s ≤ ENNReal.ofReal C ↔ ∀ x ∈ s, ‖g x‖ ≤ C := by
  simp only [supNormOn, iSup_le_iff, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC,
    Subtype.forall]

theorem holderSeminormOn_le_iff_holderOnWith :
    holderSeminormOn g s α ≤ ENNReal.ofReal C ↔ HolderOnWith C.toNNReal α.toNNReal g s := by
  rw [holderSeminormOn, ← HolderWith.restrict_iff]
  constructor
  · intro h
    have hm := eHolderNorm_lt_top.mp (h.trans_lt ENNReal.ofReal_lt_top)
    exact hm.holderWith.mono (ENNReal.coe_le_coe.mp (hm.coe_nnHolderNorm_eq_eHolderNorm.le.trans h))
  · exact fun h => h.eHolderNorm_le

theorem holderSeminormOn_le_iff (hα : 0 ≤ α) (hC : 0 ≤ C) :
    holderSeminormOn g s α ≤ ENNReal.ofReal C ↔
      ∀ x ∈ s, ∀ y ∈ s, ‖g y - g x‖ ≤ C * dist y x ^ α := by
  rw [holderSeminormOn_le_iff_holderOnWith]
  constructor
  · intro h x hx y hy
    simpa only [dist_eq_norm,Real.coe_toNNReal _ hC,Real.coe_toNNReal _ hα] using h.dist_le hy hx
  · intro h x hx y hy
    rw [edist_dist,edist_dist, Real.coe_toNNReal _ hα, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ hC, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα,
      ← ENNReal.ofReal_mul hC,dist_eq_norm (g x)]
    exact ENNReal.ofReal_le_ofReal (h y hy x hx)

end Bounds

variable {n : ℕ} {u : ComplexModel n → ℝ} {s : Set (ComplexModel n)} {β C : ℝ}

/-- The component estimate immediately gives the full norm used in
the two papers, including the three separate suprema. -/
theorem C2BetaBound.full_norm (h : C2BetaBound u s β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    c2HolderNorm u s β ≤ ENNReal.ofReal (4*C) := by
  rw [show 4*C = C+C+C+C by ring, ENNReal.ofReal_add (by positivity) hC,
    ENNReal.ofReal_add (by positivity) hC, ENNReal.ofReal_add hC hC]
  refine add_le_add (add_le_add (add_le_add ((supNormOn_le_iff hC).mpr ?_)
    ((supNormOn_le_iff hC).mpr ?_)) ((supNormOn_le_iff hC).mpr ?_))
    ((holderSeminormOn_le_iff hβ hC).mpr h.holder)
  · intro x hx
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ u x))).trans
      ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ u) x))).trans (h.size x hx))
  · intro x hx
    exact (le_add_of_nonneg_left (abs_nonneg (u x))).trans
      ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ u) x))).trans (h.size x hx))
  · intro x hx
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (norm_nonneg _))).trans (h.size x hx)

end PDEWeak
