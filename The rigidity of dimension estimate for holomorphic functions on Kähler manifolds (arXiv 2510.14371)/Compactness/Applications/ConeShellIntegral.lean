import Applications.ConeShellMean
import Applications.ConeFrameComplex

/-!
# Local approximation of a frame coordinate in squared mean

The trivial auxiliary weight in the ball solution estimate turns the
Cauchy–Riemann defect into squared approximation error. The local
mean inequality then bounds the size of the holomorphic approximant.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))



variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

open UniformWeight KahlerRigidity

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem shell_coordinate_L2 (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hsolve : BallSolve K n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : X) (R δ : ℝ), 0 < R → 0 < δ → δ ≤ 1/1000 →
    ∀ {k : ℕ} (b : Fin k → X → ℝ) (u : X → ℝ), Sharp K q R δ u → Frame D q R δ b →
    ∀ i, let F := frameCoordinate K q u (b i)
    ∃ f : X → ℂ, MDifferentiableOn Iₙ Iℂ f (ball q (3*R/5)) ∧
      IntegrableOn (fun y => ‖f y - F y‖^2) (ball q (3*R/5)) g.volumeMeasure ∧
      (∫ y in ball q (3*R/5), ‖f y - F y‖^2 ∂g.volumeMeasure) ≤
        C * δ * R^2 * g.volumeMeasure.real (ball q R) ∧
      (∀ y ∈ ball q (3*R/5), ‖F y‖ ≤ 6*R) := by
  obtain ⟨C,hC,h⟩ := hsolve
  refine ⟨16*C,by positivity,?_⟩
  intro q R δ hR hp hδ k b u hu hb i F
  have h₀ : δ ≤ 1 := by linarith
  obtain ⟨hr,hi⟩ := frameCoordinate_smooth K q hu.smooth (hb.smooth i)
  have hflat (x : X) (_ : x ∈ ball q R) (v : T x) :
      0 ≤ K.planeTrace (fun _ => (0:ℝ)) x v := by
    have he (w : T x) : D.hessian (fun _ => (0:ℝ)) x w w = 0 := by
      simpa using D.hessian_const_mul 0 (fun _ => (0:ℝ)) x w w
    rw [planeTrace,he,he,add_zero]
  obtain ⟨f,hf,hint,hbnd⟩ := h q R u hR (hu.weaken K hδ) (fun x => (F x).re)
    (fun x => (F x).im) (fun _ => 0) hr hi contMDiff_const hflat
  have he (x : X) : ((F x).re : ℂ) + Complex.I * (F x).im = F x := by
    rw [mul_comm,Complex.re_add_im]
  simp only [he,neg_zero,Real.exp_zero,mul_one] at hint hbnd
  refine ⟨f,hf,hint,?_,?_⟩
  · have hh := (hb.coordinate_dbar_mean K hu hR h₀ i).le
    exact hbnd.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))
  intro y hy
  obtain ⟨h₁,h₂⟩ := hb.coordinate_bound K hu hc hd h₀ i
    (ball_subset_ball (show 3*R/5 ≤ R by linarith) hy)
  exact (Complex.norm_le_abs_re_add_abs_im (F y)).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

omit [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X] [ConnectedSpace X] in
theorem shell_integral_control {μ : Measure X} {C : ℝ} (hC : 0 < C)
    (hR : 0 < R) (hδ : δ ≤ 1) (hvol : μ (ball q R) ≠ ⊤)
    {f F : X → ℂ} (hf : ContinuousOn f (ball q (3*R/5)))
    (hi : IntegrableOn (fun y => ‖f y - F y‖^2) (ball q (3*R/5)) μ)
    (he : (∫ y in ball q (3*R/5), ‖f y - F y‖^2 ∂μ) ≤ C * δ * R^2 * μ.real (ball q R))
    (hF : ∀ y ∈ ball q (3*R/5), ‖F y‖ ≤ 6*R) :
    IntegrableOn (fun y => ‖f y‖^2) (ball q (3*R/5)) μ ∧
      (∫ y in ball q (3*R/5), ‖f y‖^2 ∂μ) ≤ (2*C+72) * R^2 * μ.real (ball q R) := by
  let S := ball q (3*R/5)
  have hs : S ⊆ ball q R := ball_subset_ball (by linarith)
  have hi' : IntegrableOn (fun _ => 72*R^2) S μ :=
    integrableOn_const (ne_top_of_le_ne_top hvol (measure_mono hs))
  have h := (hi.const_mul 2).add hi'
  have hb : ∀ y ∈ S, ‖f y‖^2 ≤ 2*‖f y - F y‖^2 + 72*R^2 := by
    intro y hy
    have h₁ := norm_sub_norm_le (f y) (F y)
    have h₂ : ‖f y‖ ≤ ‖f y - F y‖ + 6*R := by linarith [hF y hy]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,sq_nonneg (‖f y - F y‖-6*R)]
  have hj : IntegrableOn (fun y => ‖f y‖^2) S μ := by
    refine h.mono' ((hf.norm.pow 2).aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball)] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb y hy
  refine ⟨hj,(setIntegral_mono_on hj h measurableSet_ball hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) hi',integral_const_mul,setIntegral_const,smul_eq_mul]
  have hμ := measureReal_mono hs hvol
  have hδ' : C * δ * R^2 * μ.real (ball q R) ≤ C * R^2 * μ.real (ball q R) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le hδ) (sq_nonneg _)) measureReal_nonneg
  dsimp only [S] at *
  linarith only [he,hδ',mul_le_mul_of_nonneg_right hμ (sq_nonneg R)]

end CheegerColding.ConePotential
