import KahlerRigidity.ExtremalSplitDefect
import PoincareLib.Geometry.Manifold.ContDiff.SpatialDerivative

/-!
# A persistence interval for strict dissipation

The integrand is jointly continuous in time and position even though
our integration by parts uses a separately frozen time slice. Strict
positivity at one point forces a uniform positive lower bound for all
cutoffs equal to one on a fixed small ball.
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


variable {u v : X → ℝ} {H : ℝ × X → ℝ} {t : ℝ} {x : X}

theorem pairing_spacetime (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (hH : ContMDiffAt (𝓘(ℝ,ℝ).prod IR) R ∞ H (t,x)) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod IR) R ∞
      (fun p => pairing D u (fun y => H (p.1,y)) p.2) (t,x) := by
  simp_rw [pairing_symm D u]
  simp only [pairing,D.inner_gradient]
  exact Poincare.Manifold.contMDiffAt_mvfderiv_spatial hH (D.contMDiffAt_gradient (hu x))

theorem contraction_spacetime (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (hH : ContMDiffAt (𝓘(ℝ,ℝ).prod IR) R ∞ H (t,x)) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod IR) R ∞
      (fun p => contraction D (fun y => H (p.1,y)) u p.2) (t,x) := by
  have ha := Poincare.Manifold.contMDiffAt_mvfderiv_spatial (pairing_spacetime D hu hH)
    (D.contMDiffAt_gradient (hu x))
  have hb := pairing_spacetime D (energy_smooth D hu) hH
  unfold contraction
  simp_rw [show ∀ (F : X → ℝ) (y : X),
      pairing D F u y = mvfderiv IR F y (D.gradient u y) from fun F y => D.inner_gradient F y _]
  exact ha.sub (contMDiffAt_const.mul hb)

theorem pointDefect_spacetime (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (hH : ContMDiffAt (𝓘(ℝ,ℝ).prod IR) R ∞ H (t,x)) (ht : 0 < t) (d : ℝ) :
    ContinuousAt (fun p : ℝ × X => pointDefect D (fun y => H (p.1,y)) u d p.1 p.2)
      (t,x) := by
  have h₁ := (contraction_spacetime D hu hH).continuousAt
  have h₂ := (pairing_spacetime D hu hH).continuousAt
  have h₃ := (energy_smooth D hu).continuous
  have h₄ := hH.continuousAt
  have h₅ := hu.continuous
  unfold pointDefect
  fun_prop (disch:=simp [ht.ne'])

variable [MeasurableSpace X] [BorelSpace X]

/-- Strict positivity of a nonnegative integrand survives localization.
Only spatial integrability on compact sets is needed. -/
theorem positive_interval (g : RiemannianMetric m X) {F : ℝ × X → ℝ}
    (hF : ∀ s, 0 < s → Continuous (fun y => F (s,y)))
    (hn : ∀ s, 0 < s → ∀ y, 0 ≤ F (s,y))
    (ht : 0 < t) (hc : ContinuousAt F (t,x)) (hp : 0 < F (t,x))
    (hb : ∀ r : ℝ, 0 < r → 0 < g.volumeMeasure.real (Metric.ball x r) ∧
      g.volumeMeasure (Metric.ball x r) < ⊤) :
    ∃ v δ r : ℝ, t < v ∧ 0 < δ ∧ 0 < r ∧
      ∀ s ∈ Icc t v, ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ →
        (∀ y, 0 ≤ χ y) → (∀ y ∈ Metric.ball x r, χ y = 1) →
          δ ≤ avg g χ (fun y => F (s,y)) := by
  let c := F (t,x)/2
  have hcp : 0 < c := half_pos hp
  have ha : ∀ᶠ p in 𝓝 (t,x), c < F p := hc.eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨hb₁,hb₂⟩ := hb r hr
  refine ⟨t+r/2,_,r,by linarith,mul_pos hb₁ hcp,hr,?_⟩
  intro s hs χ hχ hχc hχp he
  have hs' := ht.trans_le hs.1
  have hi := avg_integrable g hχ hχc (hF s hs')
  have hl : g.volumeMeasure.real (Metric.ball x r) * c =
      ∫ _y in Metric.ball x r, c ∂g.volumeMeasure := by rw [setIntegral_const,smul_eq_mul]
  rw [hl]
  apply le_trans (b:=∫ y in Metric.ball x r, χ y * F (s,y) ∂g.volumeMeasure)
  · refine setIntegral_mono_on (integrableOn_const hb₂.ne) hi.integrableOn
      Metric.isOpen_ball.measurableSet (fun y hy => ?_)
    rw [he y hy,one_mul]
    apply le_of_lt
    refine hr' (show (s,y) ∈ Metric.ball (t,x) r from ?_)
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩) (Metric.mem_ball.mp hy)
  exact setIntegral_le_integral hi (Eventually.of_forall fun y =>
    mul_nonneg (hχp y) (hn s hs' y))

end KahlerRigidity.ExtremalSplit
