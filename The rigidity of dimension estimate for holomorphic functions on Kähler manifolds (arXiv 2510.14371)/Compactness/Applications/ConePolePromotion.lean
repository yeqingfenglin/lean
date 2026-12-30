import Applications.ConePoleNormalize
import Applications.ConePoleWeight
import Applications.ConePoleError
import Applications.ConeShellMean

/-!
# Promoting holomorphic separation from a child shell to the parent ball

Take a regularization parameter chosen at the original finite scale.
The weighted error is small at the parent center by the radial gap,
and it is small at the child center by testing on a tiny ball around
the pole. No limiting argument on the solutions is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

open UniformWeight RiemannianMetric

variable {q x : X} {R r s a c A B L C M ε : ℝ} {u χ φ : X → ℝ} {f : X → ℂ}


variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
variable {K} {H V E t : ℝ}

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem promote [ProperSpace X]
    (hu : Sharp K q R (1/1000) u) (hR : 0 < R)
    (hx : R/10 ≤ dist q x) (hx' : dist q x ≤ R/4)
    (hc : 0 < c) (hs : c*R ≤ s) (hs' : s ≤ R/12)
    (hH : 0 < H) (hmean : LocalMean n g.volumeMeasure H)
    (hv : g.volumeMeasure.real (ball q R) ≤ V * R^(2*n))
    (hA : 0 < A) (hC : 0 < C) (ht : 0 < t) (ht' : t ≤ 1/10)
    (hq : H*(Real.exp (11*A/10000) * E) ≤ (1/100)^(2*n) * (1/4)^2)
    (htest : H * (Real.exp (A + polePower n * Real.log ((1+C)*t)) * E) ≤
        (c*t)^(2*n) * (1/4)^2)
    (hχ : Cutoff D x s χ)
    {ℓ : X → ℝ} (hl : ∀ y, ℓ y ≤ 0)
    (hl' : ∀ y, dist x y ≤ s/10 → ℓ y ≤ Real.log (t + C*(dist x y/s)^2))
    (h : Approximation n g.volumeMeasure (ball q (3*R/5)) R E f χ (weight n A R u ℓ)) :
    ∃ F : X → ℂ, MDifferentiableOn IC 𝓘(ℂ,ℂ) F (ball q (R/2)) ∧
      F q = 0 ∧ (∀ y ∈ ball q (R/2), ‖F y‖ ≤ 4*supConstant n H E A V) ∧ 1 ≤ ‖F x‖ := by
  let _ := g.volumeMeasure_isLocallyFinite
  have h₀ : ‖f q‖ ≤ 1/4 := by
    refine h.at_center hχ.smooth.continuous hH hmean hR hq
      (ball_subset_ball (by linarith)) (weight_near_center hu hR hA hl) ?_
    intro y hy
    exact hχ.zero y (by linarith only [hx,hs',mem_ball.mp hy,dist_triangle x y q,dist_comm q x,hR])
  have h₁ : ‖f x - 1‖ ≤ 1/4 := by
    refine h.at_pole hχ.smooth.continuous hH hmean hR hc hC ht ht' htest hs ?_
      (fun y hy => hχ.one y (by linarith only [hy,dist_nonneg (x:=x) (y:=y)])) ?_
    · apply ball_subset_ball'
      linarith only [hx',hs',hR,dist_comm q x]
    · intro y hy
      have hmem : y ∈ ball q R := by
        rw [mem_ball,dist_comm]
        linarith only [hx',hs',hy,hR,dist_triangle q x y]
      exact add_le_add (radial_upper hu hR hA hmem)
        (mul_le_mul_of_nonneg_left (hl' y hy) (polePower_pos _).le)
  refine normalize hR h.holo h₀ h₁ (fun y hy =>
    h.sup hχ.smooth.continuous hχ.range hH hmean hR hv ?_ hy)
  intro y hy
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (polePower_pos n).le (hl y))).trans (radial_upper hu hR hA hy)

end ConePole

open ConePole

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- Uniform promotion with the same radius and shell fractions as in
the induction on the rank of the approximate frame. -/
theorem shell_promotion (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hsolve : BallSolve K n) : ShellPromotion K n := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨Z,hZ,hsolve⟩ := hsolve
  obtain ⟨_,V,_,hV,_,hvol'⟩ := cone_volume_bounds K hdim hc hd hb hvol
  obtain ⟨H,hH,hmv⟩ := local_shell_mean K ha hm hdim hc hd hb hvol
  have hmean : LocalMean n g.volumeMeasure H := by
    intro y r hr F hF hi
    exact hmv y r hr F hF hi y (by rw [dist_self]; positivity)
  intro c hc' N B _
  obtain ⟨C,hC,hpole⟩ := shell_poles K ha hm hc hd hb N B
  have hP := loss_pos hZ hV hc'
  obtain ⟨A,hA,hA',hgap⟩ := choose_coefficient n (polePower n * C / c^2) hH hP
  let E := loss Z V c * Real.exp (-(14*A/10000))
  have hE : 0 < E := mul_pos hP (Real.exp_pos _)
  obtain ⟨t,ht,ht',htest⟩ := choose_parameter n hH hE A hc' hC
  refine ⟨4*supConstant n H E A V,mul_pos (by norm_num) (supConstant_pos _ _ _ _ _),?_⟩
  intro q R hR x s u hu hx hx' hs hs' hfam
  have hs₀ := (mul_pos hc' hR).trans_le hs
  obtain ⟨L,hL⟩ := hpole x s hs₀ hfam
  obtain ⟨hℓ,hl,h₀,h₁,htr⟩ := hL t ht
  obtain ⟨χ,hχ⟩ := cutoff_exists K hc hd hb x hs₀
  let φ := weight n A R u (L t)
  obtain ⟨hφ,hpos⟩ := weight_psh hu hR hc' hs hC hA hA' hℓ htr
  obtain ⟨f,hf,hi,he⟩ := hsolve q R u hR hu χ (fun _ => 0) φ hχ.smooth contMDiff_const hφ hpos
  have hw := weight_transition (n:=n) hu hR hA hx hs' h₀
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at hi he
  have hf' := hχ.approximation (K:=K) hZ hc' hR hs (hvol' q R hR) hφ hw hf hi he
  exact promote hu hR hx hx' hc' hs hs' hH hmean (hvol' q R hR)
    hA hC ht ht' hgap htest hχ hl h₁ hf'

end CheegerColding.ConePotential
