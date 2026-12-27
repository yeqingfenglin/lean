import PDEWeak.LLZDomainCharts
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior estimates on an open domain

A single bound applies to all domains with the same prescribed margin.
The estimates give twice continuous differentiability throughout the
domain and a uniform Hölder bound on each relatively compact subset.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Metric Set TopologicalSpace InteriorCMA
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {α β K m L U a : ℝ}
local notation "X" => ComplexModel n

/-- Domain data measured in the ambient real norms. -/
structure InteriorData (Ω : Opens X) (u f : X → ℝ) (α β K m M L U : ℝ) : Prop where
  equation : BTSolution Ω u f
  size : ∀ z ∈ Ω, |u z| + ‖fderiv ℝ u z‖ ≤ U
  gradient : GradientBound u Ω α K
  bounds : ∀ z ∈ Ω, m ≤ f z ∧ f z ≤ M
  holder : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * dist y x ^ β

/-- Quantitative estimate with a positive interior margin, written as a
ball inclusion to include empty subsets and the full ambient domain. -/
theorem interior_c2beta_on_subdomain (ha : 0 < a) (hβ : 0 < β) (hK : 0 < K)
    (hm : 0 < m) (M : ℝ) (hL : 0 ≤ L) (hU : 0 ≤ U) (unit : UnitEstimate n α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Opens X) (s : Set X),
      (∀ p ∈ s, ball p (a*2) ⊆ Ω) →
      ∀ u f : X → ℝ, InteriorData Ω u f α β K m M L U → C2BetaBound u s β C := by
  obtain ⟨D,hD,h⟩ := unit _ _ M _ _ (show 0 < a^(-(1-α))*K by positivity)
    hm (show 0 ≤ L*a^β by positivity) (show 0 ≤ (a^2)⁻¹ * U + a⁻¹ * U by positivity)
  let C := max (U+D) (max (D*(a⁻¹)^β) (2*D/a^β))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < U+D) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro Ω s hroom u f hu
  have hi : s ⊆ Ω := fun p hp => hroom p hp (mem_ball_self (by positivity))
  have hlocal (p : X) (hp : p ∈ s) : C2BetaBound (zoom p a u) (ball 0 1) β D := by
    have hmap : MapsTo (fun z => p + a • z) (ball (0:X) 2) Ω :=
      fun _ hz => hroom p hp (zoom_mem p ha hz)
    have hg : GradientBound u (ball p (a*2)) α K :=
      ⟨fun _ hz => hu.gradient.diff _ (hroom p hp hz),
        fun _ hx _ hy => hu.gradient.holder _ (hroom p hp hx) _ (hroom p hp hy)⟩
    exact h _ _ (hu.equation.zoom ha hmap) (fun _ hz =>
      Domain.zoom_size ha (hu.size _ (hmap hz)) (hu.gradient.diff _ (hmap hz)))
      (GradientBound.zoom ha hg) (fun _ hz => hu.bounds _ (hmap hz))
      (pull_holder ha hmap hu.holder)
  have ht (p : X) (hp : p ∈ s) := Domain.from_chart ha (hlocal p hp)
  refine ⟨fun x hx => (ht x hx).1.contDiffWithinAt,?_,?_⟩
  · intro x hx
    exact (add_le_add (hu.size x (hi hx)) (ht x hx).2.1).trans (le_max_left _ _)
  intro x hx y hy
  rcases lt_or_ge (dist y x) a with hnear | hfar
  · exact ((ht x hx).2.2 y hnear).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  have hb := (norm_sub_le (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) x)).trans
    (add_le_add (ht y hy).2.1 (ht x hx).2.1)
  rw [← two_mul] at hb
  have h2 : 2*D/a^β ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact hb.trans (((div_le_iff₀ (by positivity : 0 < a^β)).mp h2).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hfar hβ.le) hC.le))

theorem interior_c2beta_on_compact (Ω : Opens X) {s : Set X}
    (hc : IsCompact (closure s)) (hs : closure s ⊆ Ω)
    (hβ : 0 < β) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (unit : UnitEstimate n α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, InteriorData Ω u f α β K m M L U →
      C2BetaBound u s β C := by
  obtain ⟨δ,hδ,hr⟩ := hc.exists_thickening_subset_open Ω.isOpen hs
  obtain ⟨C,hC,h⟩ := interior_c2beta_on_subdomain (half_pos hδ) hβ hK hm M hL hU unit
  refine ⟨C,hC,h Ω s ?_⟩
  intro p hp
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (ball_subset_thickening (subset_closure hp) δ).trans hr

/-- Local differentiability and compact-interior Hölder bounds. -/
theorem interior_c2beta_local (Ω : Opens X)
    (hβ : 0 < β) (hK : 0 < K) (hm : 0 < m) (M : ℝ)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (unit : UnitEstimate n α β) :
    (∀ u f : X → ℝ, InteriorData Ω u f α β K m M L U → ContDiffOn ℝ 2 u Ω) ∧
    ∀ s : Set X, IsCompact (closure s) → closure s ⊆ Ω →
      ∃ C : ℝ, 0 < C ∧ ∀ u f : X → ℝ, InteriorData Ω u f α β K m M L U →
        C2BetaBound u s β C := by
  refine ⟨?_, fun _ hc hs => interior_c2beta_on_compact Ω hc hs hβ hK hm M hL hU unit⟩
  intro u f hu p hp
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hp)
  obtain ⟨C,_,h⟩ := interior_c2beta_on_subdomain (show 0 < r/4 by positivity)
    hβ hK hm M hL hU unit
  have hroom : ∀ q ∈ ball p (r/2), ball q (r/4*2) ⊆ Ω := by
    intro q hq x hx
    exact hs (mem_ball.mpr (by linarith [mem_ball.mp hx,mem_ball.mp hq,dist_triangle x q p]))
  exact ((h Ω _ hroom u f hu).smooth.contDiffAt
    (ball_mem_nhds p (half_pos hr))).contDiffWithinAt

end PDEWeak
