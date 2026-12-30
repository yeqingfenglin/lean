import Applications.RadialFrequency
import Applications.ConeShellMean
import Applications.ConeFrameBall

/-!
# Differential bound for transferring radial homogeneity

The Cheng–Yau estimates on the real and imaginary parts control
the whole differential on a smaller ball by the maximum modulus.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace CheegerColding.ConeEuler

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure
open KahlerRigidity.ExtremalSplit ConePotential RadialFrequency

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {p x : X} {R ε α M : ℝ} {f : X → ℂ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))

def gradientCost (m : ℕ) : ℝ := 2 * sizeFactor m 2 0

theorem gradientCost_pos (m : ℕ) : 0 < gradientCost m :=
  mul_pos (by norm_num) (sizeFactor_pos m (by norm_num) _)

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem differential_sq (D : LeviCivitaData g) (u : X → ℝ) (x : X) (v : TX x) :
    (mvfderiv Iᵣ u x v)^2 ≤ energy D u x * g.inner x v v := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (UniformWeight.abs_mvfderiv_le D u x v) 2
  rw [sq_abs,mul_pow] at h
  change _ ≤ (Real.sqrt (energy D u x))^2 * (Real.sqrt (g.inner x v v))^2 at h
  rwa [Real.sq_sqrt (energy_nonneg _ _ _),Real.sq_sqrt (inner_nonneg _ _ _)] at h

open private mvfderiv_part from KahlerRigidity.LiuPluriharmonic

omit [MeasurableSpace X] [BorelSpace X] in
theorem differential_bound (ha : K.AtlasCompatible n) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hR : 0 < R) (hf : f ∈ holomorphicAlgebra n)
    (hx : x ∈ ball p (2*R)) (v : TX x) :
    ‖mvfderiv Iᵣ f x v‖^2 ≤
      gradientCost m * maxModulus p f (32*R)^2 / R^2 * g.inner x v v := by
  let _ := proper_of_complete hc hd
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  obtain ⟨hu,hv⟩ := smooth_parts hs
  have hΔ := K.laplacian_pair hu hv (K.isCR_of_mvfderiv hs hl)
  let M := maxModulus p f (32*R)
  have hM : 0 ≤ M := GrowthApproximation.modulus_nonneg p hs.continuous (by positivity)
  have part (u : X → ℝ) (h : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
      (hΔ' : ∀ y, D.laplacian u y = 0) (hh : ∀ y, |u y| ≤ ‖f y‖) :
      (mvfderiv Iᵣ u x v)^2 ≤ sizeFactor m 2 0 * M^2/R^2 * g.inner x v v := by
    apply (differential_sq D u x v).trans
    apply mul_le_mul_of_nonneg_right _ (inner_nonneg _ _ _)
    refine (outer_bound K hm hc hd hb hR (by norm_num : (0:ℝ)<2) hM h hΔ'
      (p:=p) (α:=0) ?_).2 _ hx
    intro y hy
    rw [Real.rpow_zero,mul_one]
    have hd' : dist p y ≤ 32*R := by rw [dist_comm]; linarith [mem_ball.mp hy]
    exact (hh _).trans (((maxModulus_spec p hs.continuous (by positivity)).2 y hd').trans
      (by change M ≤ _; linarith))
  have h₁ := part _ hu (fun y => (hΔ y).1) (fun _ => Complex.abs_re_le_norm _)
  have h₂ := part _ hv (fun y => (hΔ y).2) (fun _ => Complex.abs_im_le_norm _)
  have he : mvfderiv Iᵣ (fun y => (f y).re) x v = (mvfderiv Iᵣ f x v).re :=
    mvfderiv_part (hs x) Complex.reCLM _
  have hi : mvfderiv Iᵣ (fun y => (f y).im) x v = (mvfderiv Iᵣ f x v).im :=
    mvfderiv_part (hs x) Complex.imCLM _
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,←he,←hi,←_root_.sq,←_root_.sq]
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold gradientCost M
  ring

end CheegerColding.ConeEuler
