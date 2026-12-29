import CheegerColding.HarmonicHeightTest
import PoincareLib.Geometry.Riemannian.Measure.LocalFinite

/-!
# A squared gradient defect bound for harmonic height approximations

The weak Green identity and the signed radial inequality are combined
before applying Cauchy-Schwarz. No positive lower bound on volume enters.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

open GradientEstimate

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem gradNorm_sq (D : LeviCivitaData g) (u : X → ℝ) (x : X) :
    (g.tangentNorm x (D.gradient u x)) ^ 2 = energy D u x :=
  Real.sq_sqrt (energy_nonneg D u x)

private theorem defect_algebra {s r q b w a M L C ε : ℝ}
    (hs : 0 ≤ s) (hsM : s ≤ M) (hr : |r| ≤ s)
    (hn : 0 ≤ q) (hq : q ≤ 1) (hb : |b| ≤ L)
    (hw : |w| ≤ ε) (ha : |a| ≤ L*M) (hC : 0 ≤ C) :
    q * (s^2 - 1)^2 + (M+1)^2 * (b * (ε - w) - (r+1) * q + C * (q * (ε - w))) ≤
      (M+1)^2 * ((q * (s^2+r) + w * a) + ((M+2)*L+2*C)*ε) := by
  have hL := (abs_nonneg b).trans hb
  have hp : 0 ≤ ε - w := sub_nonneg.mpr (abs_le.mp hw).2
  have hp' : ε - w ≤ 2*ε := by linarith only [(abs_le.mp hw).1]
  have hb' := mul_le_mul ((le_abs_self b).trans hb) hp' hp hL
  have hc' := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hp hq).trans hp') hC
  have ha' : -(w*a) ≤ ε*(L*M) := (neg_le_abs (w*a)).trans (by
    rw [abs_mul]; exact mul_le_mul hw ha (abs_nonneg _) ((abs_nonneg _).trans hw))
  have h₁ : q * (s^2 - 1)^2 ≤ (M+1)^2 * (q*(s^2+2*r+1)) := by
    have ha₂ : (s-1)^2 ≤ s^2 + 2*r + 1 := by nlinarith only [(abs_le.mp hr).1]
    calc
      _ = (s+1)^2 * (q*(s-1)^2) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity)
        (add_le_add_left hsM 1) 2) (mul_le_mul_of_nonneg_left ha₂ hn) (by positivity)
        (sq_nonneg _)
  have h₂ : (b * (ε - w) - (r+1) * q + C * (q * (ε - w))) + q*(s^2+2*r+1) ≤
      (q * (s^2+r) + w * a) + ((M+2)*L+2*C)*ε := by
    linarith only [hb',hc',ha']
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (M+1))]

/-- Squared error in the energy density. The cutoff requires just a
gradient bound, and the right side is linear in the uniform error. -/
theorem harmonic_defect_weighted (D : LeviCivitaData g) (hm : 0 < m)
    (hcomp : MetricComplete g) {k A : ℝ} (hk : 0 ≤ k) (hA : 0 < A)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (p : X) (c ε : ℝ) {u χ : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (hc : HasCompactSupport u)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ) (hs : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hq : ∀ x, χ x ≤ 1)
    (hh : ∀ x ∈ tsupport χ, D.laplacian u x = 0)
    (ha : ∀ x ∈ tsupport χ, A ≤ (g.edist p x).toReal)
    (he : ∀ x ∈ tsupport χ, |u x + (g.edist p x).toReal - c| ≤ ε)
    {M L : ℝ} (hM : ∀ x ∈ tsupport χ, g.tangentNorm x (D.gradient u x) ≤ M)
    (hL : ∀ x ∈ tsupport χ, g.tangentNorm x (D.gradient χ x) ≤ L) :
    (∫ x, χ x * (energy D u x - 1)^2 ∂g.volumeMeasure) ≤
      (M+1)^2 * ((M+2)*L+2*((m:ℝ)*(A⁻¹+k))) * ε * g.volumeMeasure.real (tsupport χ) := by
  let C := (m:ℝ)*(A⁻¹+k)
  let K := ((M+2)*L+2*C)*ε
  let S := tsupport χ
  let μ := g.volumeMeasure
  let B := fun x => χ x * (energy D u x - 1)^2
  let T := heightTest D p c ε C u χ
  let G := fun x => χ x * (energy D u x + radialPair D p u x) +
      (u x + (g.edist p x).toReal - c) * g.inner x (D.gradient χ x) (D.gradient u x)
  have hS : IsCompact S := hs
  have hI : Integrable B μ :=
    (hχ.continuous.mul (((smooth_energy D hu).continuous.sub continuous_const).pow 2
      )).integrable_of_hasCompactSupport hs.mul_right
  have hT : Integrable T μ := heightTest_integrable D p c ε C hu hc hχ hs
  have hT₀ : 0 ≤ ∫ x, T x ∂μ := heightTest_nonneg D hm hcomp hk hA hRic p c ε hu hc hχ hs
    hn ha (fun x hx => (abs_le.mp (he x hx)).2)
  have hG : Integrable G μ ∧ (∫ x, G x ∂μ) = 0 := green_harmonic_height D p c hu hc hχ hh
  have hK : IntegrableOn (fun _ => K) S μ := continuousOn_const.integrableOn_compact hS
  have hleft : Integrable (fun x => B x + (M+1)^2*T x) μ := hI.add (hT.const_mul _)
  have hright : IntegrableOn (fun x => (M+1)^2*(G x + K)) S μ :=
    (hG.1.integrableOn.add hK).const_mul _
  have hle := setIntegral_mono_on_ae hleft.integrableOn hright hS.measurableSet (by
    filter_upwards [ae_radialPair_le D p] with x hx hxs
    have hb := (hx χ).trans (hL x hxs)
    have ha' : |g.inner x (D.gradient χ x) (D.gradient u x)| ≤ L*M := by
      rw [D.inner_gradient]
      exact (D.abs_mvfderiv_le_gradient_norm χ x (D.gradient u x)).trans
        (mul_le_mul (hL x hxs) (hM x hxs) (Real.sqrt_nonneg _) ((abs_nonneg _).trans hb))
    have h := defect_algebra (show 0 ≤ g.tangentNorm x (D.gradient u x) from Real.sqrt_nonneg _) (hM x hxs) (hx u) (hn x) (hq x)
      hb (he x hxs) ha' (show 0 ≤ C by unfold C; positivity)
    rw [gradNorm_sq] at h
    exact h)
  have hl0 (x) (hx : x ∉ S) : B x + (M+1)^2*T x = 0 := by
    simp [B,T,heightTest_zero D p c ε C u hx,image_eq_zero_of_notMem_tsupport hx]
  have hg0 (x) (hx : x ∉ S) : G x = 0 := by
    simp [G,image_eq_zero_of_notMem_tsupport hx,D.gradient_eq_zero_of_notMem_tsupport hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl0, integral_add hI (hT.const_mul _),
    integral_const_mul,integral_const_mul,integral_add hG.1.integrableOn hK,
    setIntegral_eq_integral_of_forall_compl_eq_zero hg0,hG.2,zero_add,setIntegral_const,
    smul_eq_mul] at hle
  exact ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hT₀)).trans hle).trans_eq
    (by dsimp only [S,K,C,μ]; ring)

end CheegerColding
