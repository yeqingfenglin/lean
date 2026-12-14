import CheegerColding.HarmonicApprox
import CheegerColding.HarmonicGradient
import CheegerColding.SplittingReduction
import CheegerColding.PointedGHProper

/-! # Realizing a Busemann coordinate by smooth harmonic functions

One sequence works on every fixed ball and on every compact subset
of the limit. Sampling maps need not be continuous.
-/

noncomputable section
set_option autoImplicit false
open PoincareMT Filter Set Metric
open scoped Topology Manifold ContDiff
namespace CheegerColding

variable {m : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
  {p : ∀ i, X i} {k : ℕ → ℝ}

/-- Squared norm of the gradient, using the connection in the source model. -/
def RicciModel.gradientSq {Z : Type*} [MetricSpace Z] {k : ℝ}
    (M : RicciModel m k Z) (h : Z → ℝ) (x : Z) : ℝ :=
  letI := M.charts
  letI := M.smooth
  M.g.inner x (M.D.gradient h x) (M.D.gradient h x)

/-- A local approximation to a normalized distance function has a
dimension-only interior gradient bound in the small-curvature regime. -/
theorem RicciModel.gradientSq_bound {Z : Type*} [MetricSpace Z] {k : ℝ}
    (M : RicciModel m k Z) (hm : 0 < m) {R : ℝ} (hR : 0 < R) (hk : k*R ≤ 1)
    {a o : Z} {h : Z → ℝ} (hh : M.IsHarmonicOn h (ball o R))
    (hb : ∀ x ∈ closedBall o R, |h x - (dist o a - dist x a)| < R)
    {x : Z} (hx : x ∈ closedBall o (R/2)) :
    M.gradientSq h x ≤ 128 * (4*(m:ℝ)+24) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ : ProperSpace Z := M.proper
  have hsup (y : Z) (hy : y ∈ ball o R) : |h y| ≤ 2*R := by
    have h₁ := abs_dist_sub_le o y a
    have h₂ := abs_le.mp (hb y (ball_subset_closedBall hy)).le
    rw [dist_comm o y] at h₁
    rw [abs_le]
    constructor <;> linarith only [h₂.1,h₂.2,(abs_le.mp h₁).1,(abs_le.mp h₁).2,mem_ball.mp hy]
  have h₀ := harmonic_gradient_estimate M.D hm M.complete M.intrinsic M.nonneg M.ricci
    hR hh.1 hh.2 hsup hx
  have h₁ : (k*R)^2 ≤ 1 := by
    have := M.nonneg
    simpa using pow_le_pow_left₀ (by positivity) hk 2
  refine h₀.trans ?_
  rw [show 16 * (4*(m:ℝ)+24) * (1/R^2 + k^2) * (2*R)^2 =
    (4*(m:ℝ)+24) * (64*(1+(k*R)^2)) by field_simp; ring, mul_comm 128]
  gcongr
  linarith only [h₁]

/-- A diagonal choice of harmonic replacements on expanding balls. -/
private theorem harmonic_sequence (M : ∀ i, RicciModel m (k i) (X i)) (B : ∀ i, X i → ℝ)
    (hh : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ i in atTop,
      ∃ h : X i → ℝ, Continuous h ∧ (M i).IsHarmonicOn h (ball (p i) R) ∧
        ∀ x ∈ closedBall (p i) R, |h x - B i x| < ε) :
    ∃ H : ∀ i, X i → ℝ, (∀ i, Continuous (H i)) ∧
      ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ i in atTop,
        (M i).IsHarmonicOn (H i) (ball (p i) R) ∧
          ∀ x ∈ closedBall (p i) R, |H i x - B i x| < ε := by
  let P (i n : ℕ) (h : X i → ℝ) := (M i).IsHarmonicOn h (ball (p i) ((n:ℝ)+1)) ∧
    ∀ x ∈ closedBall (p i) ((n:ℝ)+1), |h x - B i x| < 1/((n:ℝ)+1)
  obtain ⟨n,hn,h⟩ := diagonal_choice (fun i j => ∃ u : X i → ℝ, Continuous u ∧ P i j u)
    (fun j => hh _ _ (by positivity) (by positivity))
  have hs (i : ℕ) : ∃ u : X i → ℝ, Continuous u ∧
      ((∃ v : X i → ℝ, Continuous v ∧ P i (n i) v) → P i (n i) u) := by
    by_cases hx : ∃ v : X i → ℝ, Continuous v ∧ P i (n i) v
    · obtain ⟨v,hv,he⟩ := hx
      exact ⟨v,hv,fun _ => he⟩
    · exact ⟨fun _ => 0,continuous_const,fun h => (hx h).elim⟩
  choose H hc hH using hs
  refine ⟨H,hc,fun R ε _ hε => ?_⟩
  have hR : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have he : Tendsto (fun i => 1/((n i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  filter_upwards [h,hR.eventually (eventually_ge_atTop R),he.eventually (gt_mem_nhds hε)]
    with i hi hri hei
  have hle : R ≤ (n i:ℝ)+1 := hri.trans (le_add_of_nonneg_right zero_le_one)
  exact ⟨(hH i hi).1.mono (ball_subset_ball hle),fun x hx =>
    ((hH i hi).2 x (closedBall_subset_closedBall hle hx)).trans hei⟩

variable {Y : Type*} [MetricSpace Y] {o : Y} (L : PointedLimit o X p)

/-- The normalized Busemann function is the locally uniform limit of
genuine harmonic functions. Neither a lower volume bound nor a smooth
structure on the limit is assumed. -/
theorem PointedLimit.harmonic_busemann (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0)) {γ : ℝ → Y} (hγ : Isometry γ) :
    ∃ H : ∀ i, X i → ℝ, (∀ i, Continuous (H i)) ∧
      (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, (M i).IsHarmonicOn (H i) (ball (p i) R) ∧
        ∀ x ∈ closedBall (p i) R, (M i).gradientSq (H i) x ≤ 128 * (4*(m:ℝ)+24)) ∧
      ∀ K : Set Y, IsCompact K →
        TendstoUniformlyOn (fun i y => H i (L.sample i y))
          (fun y => busemann γ y - busemann γ o) atTop K := by
  obtain ⟨t,a,b,_,ha,hb,he,h₁,_⟩ := L.ricci_line_poles hm M hk hγ
  let B (i : ℕ) (z : X i) := dist (p i) (a i) - dist z (a i)
  have hpt (y : Y) : Tendsto (fun i => B i (L.sample i y)) atTop
      (𝓝 (busemann γ y - busemann γ o)) := by
    simpa only [L.base,sub_sub_sub_cancel_left,B] using (h₁ y).sub (h₁ o)
  obtain ⟨H,hc,hH⟩ := harmonic_sequence (p := p) M B
    (fun _ _ hR hε => eventually_harmonic_height hm M hk ha hb he hR hε)
  refine ⟨H,hc,?_,?_⟩
  · intro R hR
    have hk' : Tendsto (fun i => k i * (2*R)) atTop (𝓝 0) := by simpa using hk.mul_const (2*R)
    have hR' : 0 < 2*R := by positivity
    filter_upwards [hH (2*R) (2*R) hR' hR', hk'.eventually (gt_mem_nhds zero_lt_one)]
      with i hi hki
    refine ⟨hi.1.mono (ball_subset_ball (by linarith)),fun x hx =>
      (M i).gradientSq_bound hm hR' hki.le hi.1 (a := a i) hi.2 ?_⟩
    rwa [show 2*R/2 = R by ring]
  intro K hK
  obtain ⟨R,hR,hsub⟩ := hK.isBounded.subset_closedBall_lt 0 o
  have hu := L.uniform_on_compact (B := B) (fun i => height_lipschitz _ _) hpt hK
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε), L.distortion R hR 1 zero_lt_one,
    hH (R+1) (ε/2) (by positivity) (half_pos hε)] with i hui hdi hi y hy
  have hd := hdi y (hsub hy) o (mem_closedBall_self hR.le)
  rw [L.base] at hd
  have hx : L.sample i y ∈ closedBall (p i) (R+1) := mem_closedBall.mpr
    (by linarith only [(abs_le.mp hd).2,mem_closedBall.mp (hsub hy)])
  refine (dist_triangle _ (B i (L.sample i y)) _).trans_lt ?_
  rw [dist_comm (B i (L.sample i y)), Real.dist_eq (H i _)]
  exact (add_lt_add (hui y hy) (hi.2 _ hx)).trans_eq (add_halves ε)

end CheegerColding
