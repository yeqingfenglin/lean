import CheegerColding.HarmonicExistence
import CheegerColding.HarmonicHeight
import CheegerColding.PointedGHRicci
import CheegerColding.VanishingExcess

/-!
# Harmonic approximations on almost nonnegative Ricci manifolds

The only input from the two poles is a lower bound on their distances
and a small triangle excess. The auxiliary smooth domain and its boundary
data are constructed inside the proof.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Set Metric
open scoped Topology Manifold ContDiff

namespace CheegerColding
variable {m : ℕ}

namespace RicciModel
variable {X : Type*} [MetricSpace X] {k : ℝ} (M : RicciModel m k X)

/-- Smoothness and the classical Laplace equation on a given open set. -/
def IsHarmonicOn (h : X → ℝ) (U : Set X) : Prop :=
  letI := M.charts
  letI := M.smooth
  ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ h U ∧ ∀ y ∈ U, M.D.laplacian h y = 0

theorem IsHarmonicOn.mono {M : RicciModel m k X} {h : X → ℝ} {U V : Set X}
    (H : M.IsHarmonicOn h U) (hs : V ⊆ U) : M.IsHarmonicOn h V := by
  let _ := M.charts
  exact ⟨H.1.mono hs,fun x hx => H.2 x (hs hx)⟩

/-- Explicit error on a closed ball of radius R/2, with τ chosen freely. -/
theorem exists_harmonic_height (hm : 0 < m)
    {p q o : X} {R L τ : ℝ} (hR : 0 < R) (hL : 4 * R ≤ L)
    (hp : L ≤ dist p o) (hq : L ≤ dist q o) (hsmall : k * R ≤ 1) (hτ : 0 < τ) :
    ∃ h : X → ℝ, Continuous h ∧ M.IsHarmonicOn h (ball o (R/2)) ∧
      ∀ x ∈ closedBall o (R/2), |h x - (dist o p - dist x p)| ≤
        τ + excess p q x + heightConstant m * R ^ 2 * (1 / L + k) := by
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  let _ : ProperSpace X := M.proper
  obtain ⟨U,hU,hi,ho,h,hc,hs,hh,hb⟩ := exists_harmonic_approx M.D M.complete M.intrinsic hR
    (by linarith only [hR,hL,hp] : R < dist p o) (fun y => dist p y - dist p o)
    (by fun_prop) τ hτ
  have hsub := ball_subset_closedBall.trans hi
  refine ⟨fun y => -h y,hc.neg,⟨hs.neg.mono hsub,?_⟩,?_⟩
  · intro y hy
    rw [show (fun z => -h z) = fun z => (-1 : ℝ) * h z by ext; simp,
      M.D.laplacian_const_mul, hh y (hsub hy), mul_zero]
  · intro x hx
    rw [dist_comm o p, dist_comm x p, show -h x - (dist p o - dist p x) =
      -(h x - (dist p x - dist p o)) by ring, abs_neg]
    exact harmonic_height_estimate_approx M.D hm M.complete M.intrinsic M.nonneg M.ricci
      hR hL hp hq hsmall hU (subset_closure.trans ho) hc.continuousOn hs hh hb
      (subset_closure (hi hx))

end RicciModel

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {k : ℕ → ℝ} {a b p : ∀ i, X i}

/-- A fixed-scale harmonic approximation on all sufficiently late sources.
The geometry may collapse and the ambient manifolds may be compact. -/
theorem eventually_harmonic_height (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : Tendsto k atTop (𝓝 0))
    (ha : Tendsto (fun i => dist (a i) (p i)) atTop atTop)
    (hb : Tendsto (fun i => dist (b i) (p i)) atTop atTop)
    (he : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ i in atTop,
      ∀ x ∈ closedBall (p i) R, excess (a i) (b i) x < ε)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ h : X i → ℝ, Continuous h ∧ (M i).IsHarmonicOn h (ball (p i) R) ∧
      ∀ x ∈ closedBall (p i) R, |h x - (dist (p i) (a i) - dist x (a i))| < ε := by
  let T (i : ℕ) := min (dist (a i) (p i)) (dist (b i) (p i))
  have ht : Tendsto T atTop atTop := tendsto_atTop.2 fun r =>
    (ha.eventually (eventually_ge_atTop r)).and (hb.eventually (eventually_ge_atTop r)) |>.mono
      fun _ h => le_min h.1 h.2
  have hc : Tendsto (fun i => heightConstant m * (2*R)^2 * (1/T i + k i)) atTop (𝓝 0) := by
    simpa only [one_div,zero_add,mul_zero,Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp ht).add hk).const_mul (heightConstant m * (2*R)^2)
  have hk' : Tendsto (fun i => k i * (2*R)) atTop (𝓝 0) := by simpa using hk.mul_const (2*R)
  have h₃ : 0 < ε/3 := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop (4*(2*R))),
    hc.eventually (gt_mem_nhds h₃),hk'.eventually (gt_mem_nhds zero_lt_one),he R _ hR h₃]
    with i hti hci hki hei
  obtain ⟨h,hcont,hhar,hbnd⟩ := (M i).exists_harmonic_height hm (by positivity) hti
    (min_le_left _ _) (min_le_right _ _) hki.le h₃
  rw [show 2*R/2 = R by ring] at hhar hbnd
  refine ⟨h,hcont,hhar,fun x hx => (hbnd x hx).trans_lt ?_⟩
  linarith only [hci,hei x hx]

end CheegerColding
