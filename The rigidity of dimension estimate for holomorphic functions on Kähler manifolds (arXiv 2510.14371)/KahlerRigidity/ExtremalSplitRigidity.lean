import KahlerRigidity.ExtremalSplitSlab
import KahlerRigidity.ExtremalSplitPersistence

/-!
# Vanishing of the heat frequency defect

A positive value at any point would survive on a small ball and on
a time interval. On every larger finite time slab the two localized
frequency inequalities have errors with uniformly small primitives.
The scalar convexity argument rules out the positive interval.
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

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)

open Liu

variable [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]
  {H : ℝ × X → ℝ} {p : X} {u v : X → ℝ} {d : ℕ}

/-- Combine the two error estimates for a holomorphic pair. -/
theorem no_defect (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hH : HeatDensity D p H) (hT : HeatTests D H)
    (hcontrol : ∀ a b : ℝ, 0 < a → a < b → ∃ c : ℝ, 0 < c ∧ ScalarControl D H a b c)
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v)
    (hΔu : ∀ x, D.laplacian u x = 0) (hΔv : ∀ x, D.laplacian v x = 0)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hbu : CutoffBounds D H u d M) (hbv : CutoffBounds D H v d N)
    (hn : ∀ t, 0 < t → ∀ x, 0 ≤ pointDefect D (fun y => H (t,y)) u d t x +
        pointDefect D (fun y => H (t,y)) v d t x)
    {t : ℝ} (ht : 0 < t) (x : X) :
    pointDefect D (fun y => H (t,y)) u d t x +
        pointDefect D (fun y => H (t,y)) v d t x = 0 := by
  let F := fun p : ℝ × X => pointDefect D (fun y => H (p.1,y)) u d p.1 p.2 +
      pointDefect D (fun y => H (p.1,y)) v d p.1 p.2
  apply le_antisymm _ (hn t ht x)
  by_contra! hpos
  have hF (s : ℝ) (hs : 0 < s) : Continuous (fun y => F (s,y)) :=
    (pointDefect_continuous D (hH.slice hs) hu _ _).add
      (pointDefect_continuous D (hH.slice hs) hv _ _)
  have hFx : ContinuousAt F (t,x) :=
    (pointDefect_spacetime D hu (hH.smoothAt ht x) ht _).add
      (pointDefect_spacetime D hv (hH.smoothAt ht x) ht _)
  have hball (r : ℝ) : Metric.ball x r = g.ball x r := by
    ext y
    change dist y x < r ↔ g.edist x y < ENNReal.ofReal r
    rw [dist_comm,hd,ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top _ _)]
  have hvol (r : ℝ) (hr : 0 < r) :
      0 < g.volumeMeasure.real (Metric.ball x r) ∧ g.volumeMeasure (Metric.ball x r) < ⊤ := by
    rw [hball]
    have hf := g.volumeMeasure_ball_lt_top hc x r
    exact ⟨ENNReal.toReal_pos (g.volumeMeasure_ball_pos x hr).ne' hf.ne,hf⟩
  obtain ⟨s,δ,r,hs,hδ,hr,hh⟩ := positive_interval g hF hn ht hFx hpos hvol
  apply no_positive_defect ht hs hδ (add_pos hM hN).le d
  intro a b ha hat hsb ε hε
  obtain ⟨c,hc',hctrl⟩ := hcontrol a b ha (hat.trans (hs.trans hsb))
  have hb := ht.trans (hs.trans hsb)
  let L := ε / (errorScale b c M d + errorScale b c N d)
  have hsum : 0 < errorScale b c M d + errorScale b c N d := by unfold errorScale; positivity
  have hL : 0 < L := div_pos hε hsum
  obtain ⟨χ,ψ,hχ,hχc,hψ,hψc,hχb,hψb,hχ1,hgrad⟩ := small_cutoffs D hc hd x r hL
  obtain ⟨I,E,P,J,T,h₁⟩ := scalar_slab hH hT ha hc' hctrl hu hΔu hM hbu
    hχ hχc hψ hψc hχb hψb hL hgrad
  obtain ⟨I',E',P',J',T',h₂⟩ := scalar_slab hH hT ha hc' hctrl hv hΔv hN hbv
    hχ hχc hψ hψc hχb hψb hL hgrad
  refine ⟨I+I',E+E',P+P',J+J',T+T',?_⟩
  intro z hz
  have hz₀ := ha.trans_le hz.1
  obtain ⟨hi,hw,hq,di,de,dt,hdi,hde,hdt,hα,hβ,hγ⟩ := h₁ z hz
  obtain ⟨hi',hw',hq',di',de',dt',hdi',hde',hdt',hα',hβ',hγ'⟩ := h₂ z hz
  have hz' : defect d z ((I+I') z) ((E+E') z) ((P+P') z) ((J+J') z) =
      avg g χ (fun y => F (z,y)) := by
    simp only [Pi.add_apply]
    rw [defect_add,hq,hq']
    exact (avg_add g hχ.continuous hχc (pointDefect_continuous D (hH.slice hz₀) hu _ _)
      (pointDefect_continuous D (hH.slice hz₀) hv _ _)).symm
  refine ⟨?_,?_,_,_,_,hdi.add hdi',hde.add hde',hdt.add hdt',?_,?_,?_,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add hi hi').trans_eq (by ring))
  · refine (abs_add_le _ _).trans ((add_le_add hw hw').trans_eq ?_)
    unfold L
    rw [← mul_add,div_mul_cancel₀ _ hsum.ne']
  · simp only [Pi.add_apply]
    rw [show di + di' - 2*(E z+E' z) = di-2*E z + (di'-2*E' z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hα hα')
  · simp only [Pi.add_apply]
    rw [show de + de' - 2*(J z+J' z) = de-2*J z + (de'-2*J' z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hβ hβ')
  · simp only [Pi.add_apply]
    rw [show P z+P' z+(E z+E' z) = P z+E z+(P' z+E' z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hγ hγ')
  · rw [hz']
    exact integral_nonneg fun y => mul_nonneg (hχb y).1 (hn z hz₀ y)
  · rw [hz']
    intro hz'
    exact hh z hz' χ hχ.continuous hχc (fun y => (hχb y).1) hχ1

/-- Equality of the order and growth exponents forces both Euler
equations and equality in matrix Harnack on the gradient direction. -/
theorem null_equations (K : ParallelComplexStructure D) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hH : HeatDensity D p H) (hT : HeatTests D H)
    (hcontrol : ∀ a b : ℝ, 0 < a → a < b → ∃ c : ℝ, 0 < c ∧ ScalarControl D H a b c)
    (hm : MatrixHarnack K H)
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) (hcr : K.IsCR u v)
    {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hbu : CutoffBounds D H u d M) (hbv : CutoffBounds D H v d N)
    {t : ℝ} (ht : 0 < t) (x : X) :
    let f := fun y => Real.log (H (t,y))
    K.planeTrace f x (D.gradient u x) + energy D u x / t = 0 ∧
      mvfderiv IR u x ((-2*t) • D.gradient f x) = d * u x ∧
      mvfderiv IR v x ((-2*t) • D.gradient f x) = d * v x := by
  intro f
  have hn := fun s hs y => complex_defect_nonneg K (hH.slice hs) hu hv hcr d s
    (hH.positive s hs y) (hm s hs y _)
  have hz := no_defect D hc hd hH hT hcontrol hu hv
    (fun x => (K.laplacian_pair hu hv hcr x).1) (fun x => (K.laplacian_pair hu hv hcr x).2)
    hM hN hbu hbv hn ht x
  obtain ⟨he,he₁,he₂⟩ := complex_defect_zero K (hH.slice ht) hu hv hcr
    (hH.positive t ht x) (hm t ht x _) hz
  have hHx := hH.positive t ht x
  have hgrad : D.gradient f x = (H (t,x))⁻¹ • D.gradient (fun y => H (t,y)) x := by
    change D.gradient (Real.log ∘ fun y => H (t,y)) x = _
    rw [D.gradient_comp (((hH.slice ht) x).mdifferentiableAt (by simp))
      (Real.differentiableAt_log hHx.ne'),Real.deriv_log]
  have hzero (w : X → ℝ) (hw : eulerError D (fun y => H (t,y)) w d t x = 0) :
      mvfderiv IR w x ((-2*t) • D.gradient f x) = d * w x := by
    rw [hgrad,← D.inner_gradient,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hw' := eq_neg_of_add_eq_zero_left hw
    unfold pairing at hw'
    rw [hw']
    field_simp
  exact ⟨he,hzero u he₁,hzero v he₂⟩

end KahlerRigidity.ExtremalSplit
