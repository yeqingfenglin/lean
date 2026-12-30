/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Heat/Kernel/Existence.lean.
-/
import KahlerRigidity.ExtremalSplitExhaustion
import KahlerRigidity.ExtremalSplitRigidity
import KahlerRigidity.ExtremalSplitParallel
import PoincareLib.Geometry.Riemannian.Heat.Kernel.Exhaustion.Equation

/-!
# Constructing the heat density from the geometry

The canonical Dirichlet exhaustion gives a positive smooth solution.
The all-time estimate supplies all polynomial moments and a coercive
potential. Scalar and matrix Li--Yau then give the Euler identities and
a parallel family of null vectors for any extremal holomorphic function.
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

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 (m+1))
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 (m+1))


open Liu

theorem exists_density [NoncompactSpace X] (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ x (v : TX x), 0 ≤ D.ricci x v v) (p : X) :
    ∃ H : ℝ × X → ℝ, HeatDensity D p H ∧
      ∃ M : ℝ, ∀ x, dist p x ^ 2 ≤ M - 192*Real.log (H (1,x)) := by
  obtain ⟨Ω,S,hnest,hcover,hDom,_⟩ := D.exists_canonical_dirichletHeatKernel_exhaustion
  let G := fun j => Dirichlet.heatKernelContinuousTime D (S j)
  have hΩmono : Monotone Ω := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (hnest j)
  have hRic' : ∀ x (v : TX x), -(0:ℝ) * g.inner x v v ≤ D.ricci x v v := by
    simpa using hRic
  have hbdd (t : ℝ) (ht : 0 < t) (x y : X) :
      BddAbove (range (fun j => G j t x y)) :=
    D.bddAbove_heatKernelContinuousTime_exhaustion (Nat.succ_pos _) hc (le_refl (0:ℝ))
      hRic' S hΩmono hcover ht x y
  let H := fun z : ℝ × X => dirichletExhaustionKernel G z.1 z.2 p
  have hs := Dirichlet.contMDiffOn_dirichletExhaustionKernel D hc (le_refl (0:ℝ))
    hRic' S hΩmono hcover
  have hsm : ContMDiffOn (𝓘(ℝ,ℝ).prod IR) R ∞ H (Ioi 0 ×ˢ univ) := by
    have hh : ContMDiffOn (𝓘(ℝ,ℝ).prod IR)
        ((𝓘(ℝ,ℝ).prod IR).prod IR) ∞ (fun q : ℝ × X => (q,p)) (Ioi 0 ×ˢ univ) :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    have hcomp := hs.comp hh (fun q hq => ⟨hq,mem_univ p⟩)
    simp only [Function.comp_def] at hcomp
    exact hcomp
  have hpos (t : ℝ) (ht : 0 < t) (x : X) : 0 < H (t,x) :=
    DirichletExhaustion.positive hDom hbdd hΩmono hcover ht x p
  have heq (t : ℝ) (ht : 0 < t) (x : X) : HasDerivAt (fun s => H (s,x))
      (D.laplacian (fun y => H (t,y)) x) t :=
    Dirichlet.hasDerivAt_dirichletExhaustionKernel_laplacian
      D hc (le_refl (0:ℝ)) hRic' S hΩmono hcover x p ht
  have hb (r : ℝ) (hr : 0 < r) :
      0 < g.volumeMeasure.real (Metric.ball p r) ∧ g.volumeMeasure (Metric.ball p r) < ⊤ := by
    rw [same_ball g hd]
    have hf := g.volumeMeasure_ball_lt_top hc p r
    exact ⟨ENNReal.toReal_pos (g.volumeMeasure_ball_pos p hr).ne' hf.ne,hf⟩
  have hA : 0 < gaussianConstant (m+1) := Real.exp_pos _
  have hgauss (t : ℝ) (ht : 0 < t) (y : X) :
      H (t,y) ≤ gaussianConstant (m+1) / g.volumeMeasure.real (Metric.ball p (Real.sqrt t)) *
        Real.exp (-dist p y ^ 2 / (192*t)) := by
    exact (DirichletExhaustion.symmetric hDom ht y p).trans_le
      (dirichlet_global_gaussian D hm hc hd hRic S hΩmono hcover ht p y)
  refine ⟨H,heatDensity_of_gaussian hsm hpos heq hb ?_ hA hgauss,?_⟩
  · intro r s hr hrs
    rw [same_ball g hd,same_ball g hd]
    exact ball_growth D hc hRic p hr hrs
  let C := gaussianConstant (m+1) / g.volumeMeasure.real (Metric.ball p 1)
  have hC : 0 < C := div_pos hA (hb 1 one_pos).1
  refine ⟨192*Real.log C,fun x => ?_⟩
  have hu : H (1,x) ≤ C * Real.exp (-dist p x ^ 2 / 192) := by
    simpa only [Real.sqrt_one,mul_one,C] using hgauss 1 one_pos x
  have hl := Real.log_le_log (hpos _ one_pos _) hu
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  linarith

variable {p : X} {H : ℝ × X → ℝ}

omit [ConnectedSpace X] in
theorem HeatDensity.tests (h : HeatDensity D p H) : HeatTests D H := by
  intro χ hχ hχc F hF t ht
  have hd := hasDerivAt_integral_test_mul (g := g) h.smooth
    (hχ.mul hF) hχc.mul_right ht
  simpa only [avg,Pi.mul_apply,mul_assoc,(h.equation t ht _).deriv] using hd

theorem HeatDensity.control (h : HeatDensity D p H)
    (hm : 0 < m) (hc : MetricComplete g) (hRic : ∀ x (v : TX x), 0 ≤ D.ricci x v v)
    (a b : ℝ) (ha : 0 < a) (_ : a < b) :
    ∃ c : ℝ, 0 < c ∧ ScalarControl D H a b c := by
  let M := 4 * ((m+1 : ℕ) : ℝ)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨2+M/a,by positivity,?_⟩
  intro t ht x
  have ht₀ := ha.trans_le ht.1
  have hly := D.liYau_bound_of_ricci_lower hm hc (le_refl (0 : ℝ))
    (by simpa using hRic) h.smooth h.positive h.equation ht₀ x
  have hpos := h.positive t ht₀ x
  rw [((h.equation t ht₀ x).log hpos.ne').deriv,mul_zero,mul_zero,add_zero] at hly
  exact heat_gradient D (h.slice ht₀) hpos
    (hly.trans (div_le_div_of_nonneg_left hM.le ha ht.1))

/-- A sharp polynomial bound at the zero supplies the full matrix
equalities for the real and imaginary parts. -/
theorem exists_log_density [NoncompactSpace X] (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {u v : X → ℝ} (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v)
    (hcr : K.IsCR u v) {d : ℕ} {C : ℝ} (hC : 0 < C)
    (hbu : ∀ x, |u x| ≤ C * dist p x ^ d)
    (hbv : ∀ x, |v x| ≤ C * dist p x ^ d) :
    ∃ f : ℝ × X → ℝ, LogHeat D f ∧ LowerBound K f ∧
      (∃ M : ℝ, ∀ x, dist p x ^ 2 ≤ M - 192*f (1,x)) ∧
      ∀ x, Null K f 1 x (D.gradient u x) ∧
        mvfderiv IR u x (dilation D f 1 x) = d * u x ∧
        mvfderiv IR v x (dilation D f 1 x) = d * v x := by
  have hRic := K.ricci_nonneg hb
  obtain ⟨H,hH,hco⟩ := exists_density D hm hc hd hRic p
  have hmat := hH.matrix K hb hm hc
  have hl : LowerBound K (Real.log ∘ H) := by
    intro t ht x w
    have he := hmat t ht x w
    unfold harnackForm at he
    change -(1/t)*g.inner x w w ≤ K.planeTrace (Real.log ∘ fun y => H (t,y)) x w
    rw [show -(1/t)*g.inner x w w = -(g.inner x w w/t) by ring]
    linarith only [he]
  have hΔ := K.laplacian_pair hu hv hcr
  obtain ⟨M,hM,he⟩ := energy_bound hm hc hd hRic hu (fun x => (hΔ x).1) hC hbu
  obtain ⟨N,hN,he'⟩ := energy_bound hm hc hd hRic hv (fun x => (hΔ x).2) hC hbv
  obtain ⟨A,hA,ha⟩ := hH.cutoff_bounds hu hC hbu hM he
  obtain ⟨B,hB,hb'⟩ := hH.cutoff_bounds hv hC hbv hN he'
  refine ⟨Real.log ∘ H,hH.logHeat,hl,hco,fun x => ?_⟩
  obtain ⟨hz,h₁,h₂⟩ := null_equations K hc hd hH hH.tests (hH.control hm hc hRic)
    hmat hu hv hcr hA hB ha hb' one_pos x
  refine ⟨?_,h₁,h₂⟩
  unfold Null
  simp only [Function.comp_apply,one_div,inv_one,neg_one_mul]
  rw [div_one] at hz
  exact eq_neg_of_add_eq_zero_left hz

end KahlerRigidity.ExtremalSplit
