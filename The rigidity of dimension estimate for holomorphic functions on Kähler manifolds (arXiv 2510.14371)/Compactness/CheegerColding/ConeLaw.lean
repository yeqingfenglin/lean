import CheegerColding.ConeVariation

/-!
# The radial cosine identity

Its metric consequences require no curvature or smoothness assumption.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

/-- Euclidean interpolation for the squared distance from every radial
segment to every test point. -/
def RadialCosineLaw {Y : Type*} [MetricSpace Y] (o : Y) : Prop :=
  ∀ (x b y : Y) (s : ℝ), 0 ≤ s → s ≤ 1 → dist o b = s * dist o x →
    dist b x = (1-s) * dist o x →
    dist y b ^ 2 = coneChord s (dist o x) (dist o y) (dist y x)

variable {Y : Type*} [MetricSpace Y] {o : Y}

theorem RadialCosineLaw.unique (h : RadialCosineLaw o)
    {x a b : Y} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : dist o a = s * dist o x) (ha' : dist a x = (1-s) * dist o x)
    (hb : dist o b = s * dist o x) (hb' : dist b x = (1-s) * dist o x) :
    a = b := by
  have ht := h x b a s hs hs' hb hb'
  rw [ha,ha',coneChord] at ht
  exact dist_eq_zero.mp (by nlinarith only [ht])

end CheegerColding