import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Bi-Lipschitz coordinate sets

The two estimates use the same real constant. The functions are
defined on the ambient space, with metric control only on the set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {S T : Set X} {K L : ℝ} {f : X → Y} {n : ℕ}

def BiLipOn (K : ℝ) (S : Set X) (f : X → Y) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ K * dist x y ∧ dist x y ≤ K * dist (f x) (f y)

def HasEuclideanChart (n : ℕ) (K : ℝ) (S : Set X) : Prop :=
  ∃ f : X → EuclideanSpace ℝ (Fin n), BiLipOn K S f

theorem BiLipOn.mono (h : BiLipOn K S f) (hs : T ⊆ S) (hK : K ≤ L) : BiLipOn L T f := by
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := h x (hs hx) y (hs hy)
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hK dist_nonneg),
    h₂.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)⟩

theorem HasEuclideanChart.mono (h : HasEuclideanChart n K S) (hs : T ⊆ S) :
    HasEuclideanChart n K T := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,hf.mono hs le_rfl⟩

theorem BiLipOn.lipschitz (h : BiLipOn K S f) (hk : 0 ≤ K) : LipschitzOnWith K.toNNReal f S :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.coe_toNNReal K hk]
    exact (h x hx y hy).1

theorem BiLipOn.injOn (h : BiLipOn K S f) : InjOn f S := by
  intro x hx y hy he
  have hd := (h x hx y hy).2
  rw [he,dist_self,mul_zero] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

theorem BiLipOn.inverse [Nonempty X] (h : BiLipOn K S f) :
    ∃ g : Y → X, LeftInvOn g f S ∧ BiLipOn K (f '' S) g := by
  classical
  let g := Function.invFunOn f S
  have hi : LeftInvOn g f S := h.injOn.leftInvOn_invFunOn
  refine ⟨g,hi,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [hi hx,hi hy]
  exact (h x hx y hy).symm

theorem chart_tolerance (hK : 1 < K) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/4 ∧ 1+16*α ≤ K ∧ 1/K ≤ 1-16*α := by
  have hk := zero_lt_one.trans hK
  have h := (div_lt_one hk).mpr hK
  refine ⟨min (1/4) (min ((K-1)/16) ((1-1/K)/16)),
    lt_min (by norm_num) (lt_min (by linarith) (by linarith)),min_le_left _ _,?_,?_⟩
  · linarith only [show min (1/4) (min ((K-1)/16) ((1-1/K)/16)) ≤ (K-1)/16 from
      (min_le_right _ _).trans (min_le_left _ _)]
  · linarith only [show min (1/4) (min ((K-1)/16) ((1-1/K)/16)) ≤ (1-1/K)/16 from
      (min_le_right _ _).trans (min_le_right _ _)]

theorem chart_via_point {p x y : X} {α s : ℝ} (hK : 0 < K) (ha : 0 < α)
    (hu : 1+16*α ≤ K) (hl : 1/K ≤ 1-16*α) (hs : s ≤ 4*dist p x)
    (hy : dist x y ≤ α*s)
    (hp : |dist (f p) (f y) - dist p y| ≤ α*s)
    (hx : |dist (f x) (f y) - dist x y| ≤ α*s) :
    dist (f p) (f x) ≤ K * dist p x ∧ dist p x ≤ K * dist (f p) (f x) := by
  have h₁ := dist_triangle_right (f p) (f x) (f y)
  have h₂ := dist_triangle (f p) (f x) (f y)
  have h₃ := mul_le_mul_of_nonneg_left hs ha.le
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right hu dist_nonneg)
    linarith only [h₁,h₃,hy,(abs_le.mp hp).2,(abs_le.mp hx).2,dist_triangle p x y]
  · rw [← div_le_iff₀' hK,div_eq_inv_mul,← one_div]
    apply le_trans (mul_le_mul_of_nonneg_right hl dist_nonneg)
    linarith only [h₂,h₃,hy,(abs_le.mp hp).1,(abs_le.mp hx).2,dist_triangle_right p x y]

end CheegerColding
