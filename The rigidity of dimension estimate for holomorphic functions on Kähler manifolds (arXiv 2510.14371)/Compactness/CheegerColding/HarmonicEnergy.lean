import CheegerColding.BochnerBall

/-!
# Simultaneous smallness of the energy defect and Hessian

A first-order uniform approximation at tolerance δ² gives a combined
squared error bounded by a fixed multiple of δ times the volume. The
volume comparison constant is uniform over all sources with k ≤ 1.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open GradientEstimate Metric

def splittingCost (m : ℕ) (M : ℝ) : ℝ :=
  let A := bochnerCost fixedProfile.L ((m:ℝ)*2)
  defectConstant m M + A * defectConstant m M + (A + (2*(m:ℝ)*M^2)^2)

theorem splittingCost_nonneg (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ splittingCost m M := by
  have hA := bochnerCost_pos fixedProfile.pos.le (by positivity : 0 ≤ (m:ℝ)*2)
  have hB := defectConstant_nonneg m hM
  unfold splittingCost
  positivity

private theorem combine_energy_bounds {a b B A A₀ J V v d k E H : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (hk : 0 ≤ k) (hkd : k ≤ d)
    (hA : 0 ≤ A) (hAA : A ≤ A₀) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hvV : v ≤ V) (hE : E ≤ a) (ha : a ≤ B*d^2*V)
    (hh : 2*d*H ≤ A*a + (A*d^2 + (J*k^2)^2)*v)
    (hb : b = B + A₀*B + (A₀ + J^2)) :
    E + H ≤ b*d*V := by
  have hV := hv.trans hvV
  have hd₂ : d^2 ≤ d := by nlinarith
  have hk₂ := (pow_le_pow_left₀ hk hkd 2).trans hd₂
  have hA₀ := hA.trans hAA
  have h1 := mul_le_mul_of_nonneg_left ha hA
  have h2 : A * (B*d^2*V) ≤ A₀ * (B*d^2*V) := by gcongr
  have h3 : (A*d^2 + (J*k^2)^2)*v ≤ (A₀*d^2 + J^2*d^2)*V := by
    rw [mul_pow J]
    gcongr
  have h4 : H ≤ (A₀*B + (A₀ + J^2))*d*V := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    have hx : 0 ≤ (A₀*B + (A₀ + J^2))*d^2*V := by positivity
    linarith only [hx,hh,h1,h2,h3]
  have h5 : E ≤ B*d*V := (hE.trans ha).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₂ hB) hV)
  rw [hb]
  linarith only [h4,h5]

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

/-- Squared error used for segment selection. -/
def splittingError (D : LeviCivitaData g) (u : X → ℝ) (x : X) : ℝ :=
  (energy D u x - 1)^2 + hessianSq D u x

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem splittingError_nonneg (D : LeviCivitaData g) (u : X → ℝ) (x : X) :
    0 ≤ splittingError D u x :=
  add_nonneg (sq_nonneg _) (hessianSq_nonneg D u x)

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem continuous_splittingError (D : LeviCivitaData g) {u : X → ℝ}
    (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) : Continuous (splittingError D u) :=
  (((smooth_energy D hu).continuous.sub continuous_const).pow 2).add
    (D.contMDiff_hessian_normSq hu).continuous

theorem real_ball_growth (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    (o : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    g.volumeMeasure.real (ball o R) ≤
      growthConstant (m+1) 1 R r * g.volumeMeasure.real (ball o r) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hR := hr.trans_le hrR
  have h := volume_growth D (by omega) hc hd hk (z := o) hr hrR
    (by intro x _; simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_mul]
         using hRic x)
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_ball_lt_top.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (growthConstant_nonneg _ _ hR hr)] at hv
  apply hv.trans
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  unfold growthConstant
  gcongr

theorem harmonic_splitting_error (D : LeviCivitaData g) (hm : 0 < m)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o p : X} {R M δ : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hkδ : k ≤ δ) (hp : R+10 ≤ dist p o)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (huc : HasCompactSupport u)
    (hh : ∀ x ∈ ball o (R+10), D.laplacian u x = 0)
    (he : ∀ x ∈ ball o (R+10), |u x - (dist o p - dist x p)| ≤ δ^2)
    (hg : ∀ x ∈ ball o (R+10), g.tangentNorm x (D.gradient u x) ≤ M) :
    (∫ x in ball o R, splittingError D u x ∂g.volumeMeasure) ≤
      splittingCost m M * growthConstant (m+1) 1 (R+10) R * δ *
        g.volumeMeasure.real (ball o R) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hk' := hkδ.trans hδ'
  have hd' := harmonic_defect_ball D hm hc hd hk hk' hRic (R := R+6) (p := p) (o := o)
    (by linarith only [hp]) hM (sq_nonneg δ) hu huc
    (by rw [show R+6+4 = R+10 by ring]; exact hh)
    (by rw [show R+6+4 = R+10 by ring]; exact he)
    (by rw [show R+6+4 = R+10 by ring]; exact hg)
  rw [show R+6+4 = R+10 by ring] at hd'
  have hsub := ball_subset_ball (x := o) (show R+6 ≤ R+10 by linarith)
  have hh' := harmonic_hessian_ball D hm hc hd hk hRic (o := o) hR.le hδ hu huc
    (fun x hx => hh x (hsub hx)) (fun x hx => hg x (hsub hx))
  rw [show 2*(m:ℝ)*k^2*M^2 = (2*(m:ℝ)*M^2)*k^2 by ring] at hh'
  have hA : bochnerCost fixedProfile.L ((m:ℝ)*(1+k)) ≤
      bochnerCost fixedProfile.L ((m:ℝ)*2) := by
    have := fixedProfile.pos
    unfold bochnerCost
    have : 1+k ≤ 2 := by linarith
    gcongr
  have hI {f : X → ℝ} (hf : Continuous f) (r : ℝ) :
      IntegrableOn f (ball o r) g.volumeMeasure :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall o r)).mono_set ball_subset_closedBall
  have hE (r : ℝ) : IntegrableOn (fun x => (energy D u x - 1)^2) (ball o r) g.volumeMeasure :=
    hI (((smooth_energy D hu).continuous.sub (continuous_const (y := (1:ℝ)))).pow 2) r
  have hH : IntegrableOn (hessianSq D u) (ball o R) g.volumeMeasure :=
    hI (D.contMDiff_hessian_normSq hu).continuous R
  have hle := setIntegral_mono_set (s := ball o R) (hE (R+6))
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall
      (fun _ hx => ball_subset_ball (by linarith : R ≤ R+6) hx))
  unfold splittingError
  rw [integral_add (hE R) hH]
  have hV := real_ball_growth D hc hd hk hk' hRic o hR (by linarith : R ≤ R+10)
  refine (combine_energy_bounds (b := splittingCost m M) hδ hδ' hk hkδ
    (bochnerCost_pos fixedProfile.pos.le (by positivity)).le hA (defectConstant_nonneg m hM)
    measureReal_nonneg (measureReal_mono hsub measure_ball_lt_top.ne) hle hd' hh' rfl).trans ?_
  exact (mul_le_mul_of_nonneg_left hV (mul_nonneg (splittingCost_nonneg m hM) hδ.le)).trans_eq
    (by ring)

end CheegerColding
