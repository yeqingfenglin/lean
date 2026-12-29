import CheegerColding.FrameNorm
import CheegerColding.UnitObstruction
import CheegerColding.MaximalTangent

/-!
# Two-sided control from a regular center to all nearby points
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {o z : Y} {D α ε K : ℝ}
    {m j : ℕ} {k : ℕ → ℝ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
    {F : DistanceFrame j Y}

def ControlsDistances (D : ℝ) (f : Y → Z) (z : Y) :=
  ∃ r : ℝ, 0 < r ∧ ∀ y, dist z y < r →
    dist (f z) (f y) ≤ D * dist z y ∧ dist z y ≤ D * dist (f z) (f y)

private theorem good_ratio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hD : 1 < D) (hα : 0 < α) (hu : 1+16*α ≤ D) (hl : 1/D ≤ 1-16*α)
    (h : |(a/b)^2 - 1| < 4*α) :
    a ≤ D*b ∧ b ≤ D*a := by
  have hh := abs_norm_error (div_nonneg ha hb.le) zero_le_one
    (c := 4*α) (by simpa using h.le)
  rw [mul_one,abs_le] at hh
  have hp := zero_lt_one.trans hD
  refine ⟨(div_le_iff₀ hb).mp (by linarith only [hh.2,hα,hu]),?_⟩
  have ht : 1/D ≤ a/b := by linarith only [hh.1,hα,hl]
  rw [div_le_div_iff₀ hp hb,one_mul,mul_comm] at ht
  exact ht

theorem regular_distance_tolerance [ProperSpace Y] (L : PointedLimit o X p)
    (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (j : ℕ) (hD : 1 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (F : DistanceFrame j Y) (x : Y),
      IsRegularPoint.{0} j x → F.Accurate ε x → ControlsDistances D F.coordinates x := by
  obtain ⟨α,hα,hα',hu,hl⟩ := chart_tolerance hD
  obtain ⟨ε,hε,hsmall⟩ := frame_tolerance j hα
  refine ⟨ε,hε,?_⟩
  intro F x hx hF
  let P (y : Y) := ¬(dist (F.coordinates x) (F.coordinates y) ≤ D * dist x y ∧
    dist x y ≤ D * dist (F.coordinates x) (F.coordinates y))
  by_contra hn
  have hbad (r : ℝ) (hr : 0 < r) : ∃ y : Y, y ≠ x ∧ dist x y < r ∧ P y := by
    by_contra hb
    apply hn
    refine ⟨r,hr,?_⟩
    intro y hy
    by_cases he : y = x
    · simp [he]
    exact Classical.byContradiction fun h => hb ⟨y,he,hy,h⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨T,d,hT,v,u,A,y,h₁,h₂,h₃,h₄⟩ := L.unit_obstruction M hk hbad hU
  let _ := hT
  obtain ⟨e⟩ := hx T v A
  let g := (IsometryEquiv.addRight (e v)).trans e.symm
  have hg : g 0 = v := by change e.symm (0 + e v) = v; simp
  obtain ⟨b,hb,ht⟩ := hF.norm_limit A hU (L.hasSegments fun i => (M i).hasSegments)
    (A.splits_lines L hm M hk) g hg hε.le hsmall (by linarith) y h₂ h₁
  obtain ⟨i,hi⟩ := ((ht.sub_const 1).abs.eventually
    (gt_mem_nhds (by linarith : |b-1| < 4*α))).exists
  have hh := good_ratio dist_nonneg (show 0 < (A.scale i).val from (A.scale i).property)
    hD hα hu hl hi
  rw [← h₃] at hh
  exact h₄ i hh

end CheegerColding
