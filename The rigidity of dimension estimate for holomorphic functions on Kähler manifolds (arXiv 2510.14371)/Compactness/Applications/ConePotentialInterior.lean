import Applications.ConePotentialReplacement
import Applications.ConePotentialCutoff

/-!
# An interior mean value estimate using the radial potential

On a ball carrying a radial potential, Poincaré has the right scaling.
We majorize a positive subharmonic function by the harmonic replacement
of its cutoff, then compare the replacement to its interior L² average
by the positive harmonic Harnack inequality.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open PoincareMT.LeviCivitaData.Dirichlet
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))

variable {u w : X → ℝ} {Ω : Set X}

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {p z : X} {R C : ℝ}

private theorem harnack_majorant (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : ∀ y v, 0 ≤ D.ricci y v v) (hR : 0 < R)
    {H : X → ℝ} (hu : ContMDiffOn Iᵣ 𝓘(ℝ,ℝ) ∞ H (ball p (8*R)))
    (hΔ : ∀ y ∈ ball p (8*R), D.laplacian H y = 0)
    (hp : ∀ y ∈ ball p (8*R), 0 < H y)
    {F : Lp ℝ 2 g.volumeMeasure} (he : H =ᵐ[g.volumeMeasure.restrict (ball p (8*R))] F)
    (hz : z ∈ ball p R) :
    (H z)^2 * g.volumeMeasure.real (ball p R) ≤
      (Real.exp (ChengYau.positiveConstant m))^2 * ‖F‖^2 := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  let L := Real.exp (ChengYau.positiveConstant m)
  have hsub : ball p R ⊆ ball p (8*R) := ball_subset_ball (by linarith)
  have hh (y : X) (hy : y ∈ ball p R) : H z ≤ L * H y := by
    have hs (t : X) (ht : dist y t < 2*(2*R)) : t ∈ ball p (8*R) := by
      rw [mem_ball]
      linarith only [hR,ht,mem_ball.mp hy,dist_triangle_left t p y]
    apply harnack hm hc hd hb (show 0 < 2*R by positivity)
    · linarith only [mem_ball.mp hz,mem_ball.mp hy,dist_triangle_right y z p]
    · exact fun t ht => hu.contMDiffAt (isOpen_ball.mem_nhds (hs t ht))
    · exact fun t ht => hΔ t (hs t ht)
    · exact fun t ht => hp t (hs t ht)
  have hi := (L2.integrable_inner F F (𝕜 := ℝ)).const_mul (L^2)
  calc
    _ = ∫ _ in ball p R, (H z)^2 ∂g.volumeMeasure := by
      rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ y in ball p R, L^2 * ⟪F y,F y⟫_ℝ ∂g.volumeMeasure := by
      refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae_restrict_of_subset hsub he]
        with y hy hy'
      rw [← hy',Real.inner_apply,← pow_two,← mul_pow]
      exact pow_le_pow_left₀ (hp z (hsub hz)).le (hh y hy) _
    _ ≤ ∫ y, L^2 * ⟪F y,F y⟫_ℝ ∂g.volumeMeasure := by
      exact setIntegral_le_integral hi
        (ae_of_all _ fun y => mul_nonneg (sq_nonneg L) (real_inner_self_nonneg (x:=F y)))
    _ = _ := by rw [integral_const_mul,← L2.inner_def,real_inner_self_eq_norm_sq]

omit [ConnectedSpace X] in
private theorem cutoff_norm (_D : LeviCivitaData g)
    {χ : X → ℝ} (hχ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hr : ∀ x, χ x ∈ Icc 0 1) (hs : tsupport χ ⊆ Ω)
    (hΩ : MeasurableSet Ω) (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w)
    (hi : IntegrableOn (fun x => w x^2) Ω g.volumeMeasure) :
    (∫ y, (χ y * w y) * (χ y * w y) ∂g.volumeMeasure) ≤
      ∫ y in Ω, w y^2 ∂g.volumeMeasure := by
  have hj := ((hχ.mul hw).continuous.mul (hχ.mul hw).continuous).integrable_of_hasCompactSupport
    hc.mul_right.mul_right (μ:=g.volumeMeasure)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω)
    (f:=fun y => (χ y * w y) * (χ y * w y)) (by
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)])]
  apply setIntegral_mono_on hj.integrableOn hi hΩ
  intro y _
  rw [← pow_two,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hr y).1 (hr y).2)

omit [ConnectedSpace X] in
private theorem cutoff_error (D : LeviCivitaData g)
    {χ : X → ℝ} (hχ : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ Ω) (hΩ : MeasurableSet Ω)
    (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w)
    (hi : IntegrableOn (fun x => w x^2) Ω g.volumeMeasure)
    (hg : ∀ y, g.inner y (D.gradient χ y) (D.gradient χ y) ≤ C) :
    (∫ y, w y^2 * g.inner y (D.gradient χ y) (D.gradient χ y) ∂g.volumeMeasure) ≤
      C * ∫ y in Ω, w y^2 ∂g.volumeMeasure := by
  have hj := ((hw.continuous.pow 2).mul
    (D.continuous_inner_gradient hχ hχ)).integrable_of_hasCompactSupport
      (D.hasCompactSupport_inner_gradient hc χ).mul_left (μ:=g.volumeMeasure)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ω)
    (f:=fun y => w y^2 * g.inner y (D.gradient χ y) (D.gradient χ y)) (by
      intro x hx
      simp [D.gradient_eq_zero_of_notMem_tsupport (mt (@hs x) hx)]),← integral_const_mul]
  apply setIntegral_mono_on hj.integrableOn (hi.const_mul _) hΩ
  intro y _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hg y) (sq_nonneg _)

def interiorFactor (m : ℕ) (C : ℝ) : ℝ :=
  (Real.exp (ChengYau.positiveConstant m))^2 * (2 + 8 * C ^ 2 * (heatCutoffConstant / 8)^2)

theorem interiorFactor_pos (m : ℕ) (C : ℝ) : 0 < interiorFactor m C := by
  unfold interiorFactor
  positivity

/-- A purely local estimate. The function w may be arbitrary outside
the large ball, provided it is globally smooth. -/
theorem interior_mean (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : ∀ y v, 0 ≤ D.ricci y v v) (hR : 0 < R)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u) (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w)
    (huΔ : ∀ y ∈ ball p (8*R), 1 ≤ D.laplacian u y)
    (hug : ∀ y ∈ ball p (8*R), g.tangentNorm y (D.gradient u y) ≤ C*R)
    (hwΔ : ∀ y ∈ ball p (48*R), 0 ≤ D.laplacian w y)
    (hp : ∀ y, 0 < w y)
    (hi : IntegrableOn (fun y => w y^2) (ball p (48*R)) g.volumeMeasure)
    (hz : z ∈ ball p R) :
    (w z)^2 * g.volumeMeasure.real (ball p R) ≤
      interiorFactor m C * ∫ y in ball p (48*R), w y^2 ∂g.volumeMeasure := by
  obtain ⟨χ,hχ,hcχ,hr,h₁,h₂,hg⟩ := ball_cutoff D hc hd hb p
    (show 0 < 8*R by positivity)
  have hs : tsupport χ ⊆ ball p (48*R) := by
    intro x hx
    rw [mem_ball,dist_comm,hd]
    have h : (g.edist p x).toReal ≤ 5*(8*R) := h₂ hx
    linarith only [h,hR]
  let q : EnergyTest D univ := ⟨fun y => χ y * w y,hχ.mul hw,hcχ.mul_right,subset_univ _⟩
  have hq (x : X) (hx : x ∈ ball p (8*R)) : (q : X → ℝ) =ᶠ[𝓝 x] w := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [mem_ball,dist_comm,hd] at hy
    exact (congrArg (· * w y) (h₁ _ hy.le)).trans (one_mul _)
  have hl (x : X) (hx : x ∈ ball p (8*R)) : 0 ≤ D.laplacian q x := by
    rw [D.laplacian_eq_of_eventuallyEq (hq x hx)]
    exact hwΔ x (ball_subset_ball (by linarith) hx)
  have hP := potential_poincare D hu huΔ hug
  obtain ⟨H,F,hH,hHΔ,hdom,he,hF⟩ := harmonic_majorant isOpen_ball
    (by positivity) hP q hl
  have hwH (x : X) (hx : x ∈ ball p (8*R)) : w x ≤ H x :=
    (hq x hx).self_of_nhds.symm.trans_le (hdom x hx)
  have hHz := harnack_majorant D hm hc hd hb hR hH hHΔ
    (fun y hy => (hp y).trans_le (hwH y hy)) he hz
  have hsmall : z ∈ ball p (8*R) := ball_subset_ball (by linarith) hz
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp z).le (hwH z hsmall) 2)
    measureReal_nonneg).trans (hHz.trans ?_)
  unfold interiorFactor
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hF.trans ?_) (sq_nonneg _)
  have hnorm : ‖testToL2 D univ q‖^2 ≤ ∫ y in ball p (48*R), w y^2 ∂g.volumeMeasure := by
    rw [← real_inner_self_eq_norm_sq,testToL2_inner]
    exact cutoff_norm D hχ hcχ hr hs measurableSet_ball hw hi
  have hE : (∫ x, g.inner x (D.gradient q x) (D.gradient q x) ∂g.volumeMeasure) ≤
      (heatCutoffConstant/(8*R))^2 * ∫ y in ball p (48*R), w y^2 ∂g.volumeMeasure :=
    (cutoff_energy D hw hχ hcχ (fun x _ => (hp x).le) (fun x hx => hwΔ _ (hs hx))).trans
      (cutoff_error D hχ hcχ hs measurableSet_ball hw hi hg)
  refine (add_le_add (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2*(4*(C*R)^2)))).trans_eq ?_
  field_simp
  ring

end CheegerColding.ConePotential
