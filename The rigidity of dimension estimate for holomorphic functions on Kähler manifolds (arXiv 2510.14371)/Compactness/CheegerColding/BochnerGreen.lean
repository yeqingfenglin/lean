import CheegerColding.BochnerAnnulus

/-!
# Green identity for a mixed Bochner test

The radial part requires no chartwise second derivative of distance.
The other summand gives quantitative control of the high energy region.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding.CutoffProfile

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

open GradientEstimate

variable (P : CutoffProfile)

def mixedTest (R δ : ℝ) (η E : X → ℝ) (x : X) (r : ℝ) : ℝ :=
  δ*P.shift R r + η x ^ 2 * posDefect δ (E x)

/-- The full divergence expression. The integral of this function vanishes. -/
def greenTerm (D : LeviCivitaData g) (o : X) (R δ : ℝ) (η E : X → ℝ) (x : X) : ℝ :=
  let r := (g.edist o x).toReal
  P.mixedTest R δ η E x r * D.laplacian E x +
    (δ * (-P.fall R r * radialPair D o E x) +
      (2*η x*posDefect δ (E x)*g.inner x (D.gradient η x) (D.gradient E x) +
        η x ^ 2 * deriv (posDefect δ) (E x) * energy D E x))

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem greenTerm_zero (D : LeviCivitaData g) (o : X) (R δ : ℝ) (η E : X → ℝ)
    (x : X) (hx : R+2 < (g.edist o x).toReal) (hη : η x = 0) :
    P.greenTerm D o R δ η E x = 0 := by
  have hz : P.shift R (g.edist o x).toReal = 0 :=
    P.zero _ (by linarith only [hx])
  simp [greenTerm,mixedTest,hz,hη,P.fall_zero (.inr hx)]

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem mixedTest_derivative (D : LeviCivitaData g)
    (o : X) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) {η E : X → ℝ}
    (hη : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ η)
    (hE : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ E) (x : X)
    (hx : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun y => (g.edist o y).toReal) x) :
    let r y := (g.edist o y).toReal
    let w y := P.mixedTest R δ η E y (r y)
    w x * D.laplacian E x + mvfderiv (𝓡 (m+1)) w x (D.gradient E x) =
      P.greenTerm D o R δ η E x := by
  let r (y : X) := (g.edist o y).toReal
  have hr : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) r x := hx
  have hη' := (hη x).mdifferentiableAt (by simp)
  have hE' := (hE x).mdifferentiableAt (by simp)
  have hχ := (P.shift_smooth R).differentiable (by simp) (r x)
  have hp := (smooth_posDefect hδ).differentiable (by simp) (E x)
  have h₁ : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (P.shift R ∘ r) x :=
    hχ.mdifferentiableAt.comp x hr
  have h₂ : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (posDefect δ ∘ E) x :=
    hp.mdifferentiableAt.comp x hE'
  have h₃ : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun y => η y * η y) x := hη'.mul hη'
  have h₄ : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ) (fun y => δ * (P.shift R ∘ r) y) x :=
    mdifferentiableAt_const.mul h₁
  have h₅ : MDifferentiableAt (𝓡 (m+1)) 𝓘(ℝ,ℝ)
      (fun y => η y * η y * (posDefect δ ∘ E) y) x := h₃.mul h₂
  have hχd := D.inner_gradient (P.shift R ∘ r) x (D.gradient E x)
  rw [D.gradient_comp hr hχ] at hχd
  have hpd := D.inner_gradient (posDefect δ ∘ E) x (D.gradient E x)
  rw [D.gradient_comp hE' hp] at hpd
  simp only [map_smul,smul_apply,smul_eq_mul,D.inner_gradient] at hχd hpd
  dsimp only [greenTerm]
  congr 1
  simp only [mixedTest,pow_two]
  change mvfderiv (𝓡 (m+1)) (fun y => δ * (P.shift R ∘ r) y +
    η y * η y * (posDefect δ ∘ E) y) x (D.gradient E x) = _
  rw [mvfderiv_fun_add h₄ h₅, mvfderiv_fun_mul (mdifferentiableAt_const (c := δ)) h₁,
    mvfderiv_fun_mul h₃ h₂, mvfderiv_fun_mul hη' hη',mvfderiv_const]
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, ← hχd, ← hpd]
  dsimp only [energy, radialPair, Function.comp_apply, fall,r]
  simp only [D.inner_gradient]
  ring

theorem greenTerm_integral (D : LeviCivitaData g)
    (o : X) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) {η E : X → ℝ}
    (hη : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ η)
    (hE : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ E) (hEc : HasCompactSupport E) :
    Integrable (P.greenTerm D o R δ η E) g.volumeMeasure ∧
      (∫ x, P.greenTerm D o R δ η E x ∂g.volumeMeasure) = 0 := by
  let w x := P.mixedTest R δ η E x (g.edist o x).toReal
  have hc : Continuous w :=
    (continuous_const.mul ((P.shift_smooth R).continuous.comp (g.continuous_toReal_edist o))).add
      ((hη.continuous.pow 2).mul ((smooth_posDefect hδ).continuous.comp hE.continuous))
  obtain ⟨hi,he⟩ := green_distance_test D o hE hEc (P.mixedTest R δ η E) hc (by
    intro a e r
    have h₁ := (P.shift_smooth R).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
    have h₂ := (smooth_posDefect hδ).of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)
    have h₃ := (smooth_in_chart hE a).comp (e a,r) contDiffAt_fst
    have h₄ := h₂.contDiffAt.comp (e a,r) h₃
    have h₅ := (smooth_in_chart hη a).comp (e a,r) contDiffAt_fst
    have h₆ := h₁.contDiffAt.comp (e a,r) (contDiffAt_snd (𝕜 := ℝ))
    have h₇ := ((contDiffAt_const (c := δ)).mul h₆).add ((h₅.pow 2).mul h₄)
    exact h₇)
  have hI : Integrable (fun x => w x * D.laplacian E x) g.volumeMeasure :=
    (hc.mul (D.continuous_laplacian hE)).integrable_of_hasCompactSupport
      (D.hasCompactSupport_laplacian hEc).mul_left
  have ha : (fun x => w x * D.laplacian E x + mvfderiv (𝓡 (m+1)) w x (D.gradient E x))
      =ᵐ[g.volumeMeasure] P.greenTerm D o R δ η E := by
    filter_upwards [g.ae_mDifferentiableAt_distance o] with x hx
    exact P.mixedTest_derivative D o R hδ hη hE x hx
  refine ⟨(hI.add hi).congr ha,?_⟩
  rw [← integral_congr_ae ha,integral_add hI hi]
  exact eq_neg_iff_add_eq_zero.mp he

end CheegerColding.CutoffProfile
