/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,

PoincareLib/Geometry/Riemannian/Heat/Kernel/Exhaustion/Gaussian.lean
and PoincareLib/Geometry/Riemannian/Heat/Kernel/Gaussian/Normalization.lean.
-/
import PoincareLib.Geometry.Riemannian.Heat.Kernel.Exhaustion.Gaussian
import KahlerRigidity.ExtremalSplitBasic

/-!
# An all-time estimate on the exhaustion kernel

Under nonnegative Ricci curvature the same constants work for every
positive time, allowing both endpoints of the frequency argument.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [PreconnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 (m+1))
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 (m+1))



omit [MeasurableSpace X] [BorelSpace X] in
theorem same_ball (g : RiemannianMetric (m+1) X)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x : X) (r : ℝ) :
    Metric.ball x r = g.ball x r := by
  ext y
  change dist y x < r ↔ g.edist x y < ENNReal.ofReal r
  rw [dist_comm,hd,ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top _ _)]

theorem ball_growth (D : LeviCivitaData g) (hc : MetricComplete g)
    (hRic : ∀ x (v : TX x), 0 ≤ D.ricci x v v)
    (x : X) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    g.volumeMeasure.real (g.ball x s) ≤
      (s/r)^(m+1)*g.volumeMeasure.real (g.ball x r) := by
  simpa using g.volumeMeasure_ball_growth_of_ricci D (Nat.succ_pos _) hc
    (le_refl (0 : ℝ)) (by simpa using hRic) x hr hrs

def gaussianConstant (n : ℕ) :=
  Real.exp (2*(n:ℝ)*Real.log 3 + 13/12 + 48*(n:ℝ)^2)

theorem dirichlet_global_gaussian (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ x (v : TX x), 0 ≤ D.ricci x v v)
    {Ω : ℕ → Set X} (S : ∀ j, Poincare.Manifold.SmoothDomain (m+1) (Ω j))
    (hΩmono : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    dirichletExhaustionKernel (fun j => Dirichlet.heatKernelContinuousTime D (S j)) t x y ≤
      gaussianConstant (m+1) / g.volumeMeasure.real (Metric.ball x (Real.sqrt t)) *
        Real.exp (-dist x y ^ 2 / (192*t)) := by
  let K := fun j => Dirichlet.heatKernelContinuousTime D (S j)
  have hK : ∀ j, Dirichlet.IsDirichletHeatKernel D (Ω j) (K j) :=
    fun j => Dirichlet.heatKernelContinuousTime_isDirichletHeatKernel D (S j)
  have hbdd : ∀ s, 0 < s → ∀ p q,
      BddAbove (range (fun j => K j s p q)) := by
    intro s hs p q
    exact D.bddAbove_heatKernelContinuousTime_exhaustion (by omega) hc
      (k := (m : ℝ) * (0:ℝ)) (by positivity)
      (fun z v => by simpa [mul_assoc] using hRic z v) S hΩmono hcover hs p q
  have hmono : ∀ s, 0 < s → ∀ p q, Monotone (fun j => K j s p q) := by
    intro s hs p q
    exact D.monotone_heatKernelContinuousTime_exhaustion S hΩmono hs p q
  let H := dirichletExhaustionKernel K
  have hmass : ∀ s, 0 < s → ∀ p,
      Integrable (H s p) g.volumeMeasure ∧
        (∫ q, H s p q ∂g.volumeMeasure) ≤ 1 := by
    intro s hs p
    exact DirichletExhaustion.mass hK hmono hbdd hs p
  have hnonneg : ∀ s, 0 < s → ∀ p q, 0 ≤ H s p q := by
    intro s hs p q
    exact DirichletExhaustion.nonneg hK hbdd hs p q
  have hsymm : ∀ s, 0 < s → ∀ p q, H s p q = H s q p := by
    intro s hs p q
    exact DirichletExhaustion.symmetric hK hs p q
  have hmeas : ∀ s, 0 < s → Measurable (fun p : X × X => H s p.1 p.2) := by
    intro s hs
    let : SecondCountableTopology X := g.secondCountableTopology
    exact measurable_dirichletExhaustionKernel hK hbdd hs
  have hharnack : ∀ a b, 0 < a → a < b → ∀ p q z,
      H a p z ≤ H b q z * Real.exp
        (2 * ((m + 1 : ℕ) : ℝ) * Real.log (b / a) +
          2 * ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (0:ℝ)) * (b - a) +
          (g.edist p q).toReal ^ 2 / (2 * (b - a))) := by
    intro a b ha hab p q z
    exact dirichletExhaustionKernel_global_harnack_of_ricci_lower D hm hc (le_refl (0:ℝ)) (by simpa using hRic)
      (fun j => (S j).isOpen) hΩmono hcover hK hmono ha hab p q z
  have hdouble : ∀ s, 0 < s → ∀ p q,
      (∫ z in g.ball p (Real.sqrt s), ∫ w in g.ball q (Real.sqrt s),
        H (3 * s) z w ∂g.volumeMeasure ∂g.volumeMeasure) ≤
      Real.sqrt (g.volumeMeasure.real (g.ball p (Real.sqrt s))) *
        Real.sqrt (g.volumeMeasure.real (g.ball q (Real.sqrt s))) *
          Real.exp (-(max ((g.edist p q).toReal - 2 * Real.sqrt s) 0) ^ 2 /
            (48 * s)) := by
    intro s hs p q
    apply DirichletExhaustion.setIntegral_setIntegral_le_of_uniform_bound
      hK hmono hbdd
      (g.volumeMeasure_ball_lt_top hc p (Real.sqrt s))
      (g.volumeMeasure_ball_lt_top hc q (Real.sqrt s)) (by positivity)
    intro j
    simpa only [K, H, show 16 * (3 * s) = 48 * s by ring] using
      (Dirichlet.setIntegral_setIntegral_heatKernelContinuousTime_ball_le
        D (S j) hc (t := 3 * s) (by positivity) p q (Real.sqrt s))
  have havg := (heatKernel_le_double_ball_integral_of_harnack hc
    hmeas hnonneg hsymm (fun s hs p => (hmass s hs p).1)
    (fun s hs p => (hmass s hs p).2) hharnack ht x y).2
  simp only [mul_zero,zero_mul,add_zero] at havg
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hsub : g.ball x r ⊆ g.ball y (dist x y + r) := by
    rw [←same_ball g hd,←same_ball g hd]
    intro z hz
    have hz' : dist z x < r := hz
    exact (dist_triangle z x y).trans_lt (by linarith)
  have hvol := (measureReal_mono hsub
    (g.volumeMeasure_ball_lt_top hc _ _).ne).trans
    (ball_growth D hc hRic y hr (by linarith [dist_nonneg (x := x) (y := y)]))
  have hv (z : X) : 0 < g.volumeMeasure.real (g.ball z r) :=
    ENNReal.toReal_pos (g.volumeMeasure_ball_pos z hr).ne'
      (g.volumeMeasure_ball_lt_top hc _ _).ne
  rw [hd] at hvol
  rw [same_ball g hd,hd]
  exact gaussian_estimate (m+1) ht ENNReal.toReal_nonneg (hv x) (hv y)
    hvol havg (hdouble t ht x y)

end KahlerRigidity.ExtremalSplit
