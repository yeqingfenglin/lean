import Applications.ConeShellIntegral

/-!
# Uniform bounds and sampling of a small squared error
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

open KahlerRigidity
variable [ConnectedSpace X] [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X]

theorem shell_uniform_bound (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : X) (R δ : ℝ), 0 < R → δ ≤ 1 →
      ∀ f F : X → ℂ, MDifferentiableOn Iₙ Iℂ f (ball q (3*R/5)) →
      IntegrableOn (fun y => ‖f y - F y‖^2) (ball q (3*R/5)) g.volumeMeasure →
      (∫ y in ball q (3*R/5), ‖f y - F y‖^2 ∂g.volumeMeasure) ≤
        C * δ * R^2 * g.volumeMeasure.real (ball q R) →
      (∀ y ∈ ball q (3*R/5), ‖F y‖ ≤ 6*R) →
      ∀ x ∈ ball q (R/2), ‖f x‖ ≤ M * R := by
  obtain ⟨_,U,_,hU,_,hup⟩ := cone_volume_bounds K hdim hc hd hb hvol
  obtain ⟨A,hA,h⟩ := local_shell_mean K ha hm hdim hc hd hb hvol
  let M := Real.sqrt (A * (2*C+72) * U * (5/3)^(2*n))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM,fun q R δ hR hδ f F hf hi he hF x hx => ?_⟩
  have hfin := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd q _ hR
  obtain ⟨hint,hbnd⟩ := shell_integral_control hC hR hδ hfin hf.continuousOn hi he hF
  have hx' : dist q x ≤ 5*(3*R/5)/6 := by
    rw [mem_ball,dist_comm] at hx
    linarith
  have hh := h q _ (by positivity) f hf hint x hx'
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (3*R/5)^(2*n) by positivity)
  refine hh.trans ((mul_le_mul_of_nonneg_left (hbnd.trans
    (mul_le_mul_of_nonneg_left (hup q R hR) (by positivity))) hA.le).trans_eq ?_)
  unfold M
  rw [mul_pow (Real.sqrt _) R,Real.sq_sqrt (by positivity)]
  have hpow : (3*R/5)^(2*n)*(5/3)^(2*n) = R^(2*n) := by rw [← mul_pow]; ring_nf
  rw [← hpow]
  ring

omit [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
    [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X] [ConnectedSpace X] in
theorem sample_small_error {μ : Measure X} {L U C r η : ℝ}
    (hl : ∀ (x : X) (r : ℝ), 0 < r → L*r^(2*n) ≤ μ.real (ball x r))
    (hu : ∀ (x : X) (r : ℝ), 0 < r → μ.real (ball x r) ≤ U*r^(2*n))
    (hC : 0 < C) (hR : 0 < R) (hp : 0 < δ)
    (hr : 0 < r) (hr' : r ≤ 1/20) (hη : 0 < η)
    (hsmall : C*δ*U < η^2 * L * r^(2*n))
    (hfin : μ (ball q R) ≠ ⊤)
    {f F : X → ℂ} (hi : IntegrableOn (fun y => ‖f y - F y‖^2) (ball q (3*R/5)) μ)
    (he : (∫ y in ball q (3*R/5), ‖f y - F y‖^2 ∂μ) ≤ C * δ * R^2 * μ.real (ball q R))
    (hx : dist q x ≤ R/3) :
    ∃ z ∈ ball x (r*R), ‖f z - F z‖ ≤ η*R := by
  have hs : ball x (r*R) ⊆ ball q (3*R/5) :=
    ball_subset_ball' (by rw [dist_comm]; nlinarith)
  have hf := ne_top_of_le_ne_top hfin (measure_mono (hs.trans (ball_subset_ball (by linarith))))
  by_contra! hn
  have h₁ := setIntegral_mono_on (integrableOn_const (C := (η*R)^2) hf)
    (hi.mono_set hs) measurableSet_ball
    (fun z hz => pow_le_pow_left₀ (by positivity) (hn z hz).le 2)
  rw [setIntegral_const,smul_eq_mul] at h₁
  have h₂ := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hz => hs hz)
  have h₃ := ((mul_le_mul_of_nonneg_right (hl x _ (mul_pos hr hR))
    (sq_nonneg (η*R))).trans h₁).trans (h₂.trans he)
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (hu q R hR) (by positivity))
  rw [mul_pow r] at h₄
  exact (mul_lt_mul_of_pos_right hsmall (show 0 < R^2 * R^(2*n) by positivity)).not_ge
    (by linarith only [h₄])

end CheegerColding.ConePotential
