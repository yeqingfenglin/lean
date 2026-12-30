import Applications.ConePoleShell
import Applications.ConePoleTrace

/-!
# Uniform logarithmic poles from a family separating an annulus

The scalar regularization is followed by truncation in logarithmic
coordinates and by extension by zero. Its support lies strictly inside
the outer boundary of the shell.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

variable {q x : X} {R A B L ε : ℝ} {u v S : X → ℝ}


/-- A coefficient depending only on the real dimension, the size of the
family and the uniform bound for its components. -/
def cost (m N : ℕ) (B : ℝ) : ℝ :=
  let M := Classical.choose cap_derivatives
  let A := sumConstant m N B
  max 1 (max (4*A) (2*M*A))

theorem cost_pos (m N : ℕ) (B : ℝ) : 0 < cost m N B :=
  zero_lt_one.trans_le (le_max_left _ _)

def localized (q : X) (R : ℝ) (S : X → ℝ) (ε : ℝ) (y : X) : ℝ :=
  if dist q y < R/4 then cap (raw ε S y) else 0

variable {K}

theorem localized_inside (h : Control K q R A S)
    (hs : ∀ y, R/10 ≤ dist q y → dist q y ≤ R/4 → 1 ≤ S y)
    (hR : 0 < R) (hε : 0 < ε) (hx : dist q x ≤ R/4) :
    localized q R S ε =ᶠ[𝓝 x] cap ∘ raw ε S := by
  rcases hx.eq_or_lt with he|hlt
  · have h₀ := cap_vanishes h hε (hs x (by linarith) he.le)
    filter_upwards [h₀] with y hy
    change (if dist q y < R/4 then cap (raw ε S y) else 0) = cap (raw ε S y)
    split
    · rfl
    · exact hy.symm
  · filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
      (gt_mem_nhds hlt)] with y hy
    exact if_pos (show dist q y < R/4 from hy)

theorem localized_outside (S : X → ℝ) (ε : ℝ) (hx : R/4 < dist q x) :
    localized q R S ε =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  exact if_neg (not_lt.mpr (show R/4 < dist q y from hy).le)

theorem localized_smooth (h : Control K q R A S)
    (hs : ∀ y, R/10 ≤ dist q y → dist q y ≤ R/4 → 1 ≤ S y)
    (hR : 0 < R) (hε : 0 < ε) :
    ContMDiff Iᵣ IR ∞ (localized q R S ε) := by
  intro y
  rcases le_or_gt (dist q y) (R/4) with hy|hy
  · exact ((cap_smooth.contMDiff.comp (raw_smooth h hε)) y).congr_of_eventuallyEq
      (localized_inside h hs hR hε hy)
  exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (localized_outside S ε hy)

theorem localized_trace (h : Control K q R (sumConstant m N B) S)
    (hs : ∀ y, R/10 ≤ dist q y → dist q y ≤ R/4 → 1 ≤ S y)
    (hR : 0 < R) (hε : 0 < ε) (x : X) (w : T x) :
    -cost m N B / R^2 * g.inner x w w ≤ K.planeTrace (localized q R S ε) x w := by
  rcases le_or_gt (dist q x) (R/4) with hx|hx
  · rw [K.planeTrace_local (localized_inside h hs hR hε hx)]
    have hh := Classical.choose_spec cap_derivatives
    exact cap_trace h hε hh.1 hh.2 (cost_pos m N B).le
      ((le_max_right _ _).trans (le_max_right _ _)) hx w
  rw [K.planeTrace_local (localized_outside S ε hx),zero_trace]
  have hw : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact (g.pos x w hw).le
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cost_pos m N B).le) (sq_nonneg _)) hw

end ConePole

open ConePole

variable [ConnectedSpace X] [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X]

/-- The regularized logarithmic pole with an explicit loss coefficient. -/
theorem shell_pole (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) {q : X} {R B : ℝ}
    (hR : 0 < R) (h : ShellFamily n q R N B) :
    ∃ L : ℝ → X → ℝ, ∀ ε : ℝ, 0 < ε →
      ContMDiff Iᵣ IR ∞ (L ε) ∧ (∀ x, L ε x ≤ 0) ∧
      (∀ x, R/4 ≤ dist q x → L ε x = 0) ∧
      (∀ x, dist q x ≤ R/10 → L ε x ≤ Real.log (ε + cost m N B * (dist q x/R)^2)) ∧
      ∀ x v, -cost m N B/R^2 * g.inner x v v ≤ K.planeTrace (L ε) x v := by
  obtain ⟨S,hS,hs⟩ := shell_control K ha hm hc hd hb hR h
  refine ⟨localized q R S,fun ε hε => ⟨localized_smooth hS hs hR hε,?_,?_,?_,
    localized_trace hS hs hR hε⟩⟩
  · intro x
    unfold localized
    split
    · exact cap_nonpos _
    · exact le_rfl
  · exact fun x hx => if_neg (not_lt.mpr hx)
  · intro x hx
    rw [localized,if_pos (show dist q x < R/4 by linarith)]
    exact cap_raw_le hS hε hx ((le_max_left _ _).trans (le_max_right _ _))

/-- The coefficient may be chosen before specifying the center and scale. -/
theorem shell_poles (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (N : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : X) (R : ℝ), 0 < R → ShellFamily n q R N B →
      ∃ L : ℝ → X → ℝ, ∀ ε : ℝ, 0 < ε →
        ContMDiff Iᵣ IR ∞ (L ε) ∧ (∀ x, L ε x ≤ 0) ∧
        (∀ x, R/4 ≤ dist q x → L ε x = 0) ∧
        (∀ x, dist q x ≤ R/10 → L ε x ≤ Real.log (ε + C*(dist q x/R)^2)) ∧
        ∀ x v, -C/R^2 * g.inner x v v ≤ K.planeTrace (L ε) x v :=
  ⟨cost m N B,cost_pos m N B,fun _ _ hR h => shell_pole K ha hm hc hd hb hR h⟩

end CheegerColding.ConePotential
