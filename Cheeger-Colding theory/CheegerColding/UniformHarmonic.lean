import CheegerColding.HarmonicLimit

/-!
# Uniform harmonic approximation of a long distance coordinate

The thresholds precede the manifold, the two poles and the center.
No solvability, gradient, boundary regularity or volume assumptions
are required from the caller.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Metric Set Filter
open scoped Topology
namespace CheegerColding

private theorem height_scales (m : ℕ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ 4*(2*R) ≤ 1/d ∧ d*(2*R) ≤ 1 ∧
      heightConstant m * (2*R)^2 * (d + d) < ε/3 := by
  have h₁ : Tendsto (fun d : ℝ => d * (2*R)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0)).mul_const (2*R)
  have h₂ : Tendsto (fun d : ℝ => heightConstant m * (2*R)^2 * (d+d)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0))
    simpa using (h.add h).const_mul (heightConstant m * (2*R)^2)
  obtain ⟨d,hd,h₃,h₄⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and
    (h₂.eventually (gt_mem_nhds (by positivity : 0 < ε/3))))).exists
  exact ⟨d,hd,(le_div_iff₀ hd).mpr (by linarith only [h₃]),by linarith only [h₃],h₄⟩

/-- Uniform C⁰ approximation and a dimension-only gradient bound.
The normalized coordinate increases toward a. -/
theorem uniform_harmonic_approximation (m : ℕ) (hm : 0 < m) (R ε : ℝ)
    (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
      ∀ {X : Type*} [MetricSpace X] {k : ℝ} (M : RicciModel m k X), k ≤ δ →
      ∀ a b o : X, T ≤ dist a o → T ≤ dist b o → excess a b o < δ →
        ∃ h : X → ℝ, Continuous h ∧ M.IsHarmonicOn h (ball o R) ∧
          (∀ x ∈ closedBall o R, |h x - (dist o a - dist x a)| < ε) ∧
          ∀ x ∈ closedBall o (R/2), M.gradientSq h x ≤ 128 * (4*(m:ℝ)+24) := by
  let η := min ε R
  have hη : 0 < η := lt_min hε hR
  have h₃ : 0 < η/3 := by positivity
  obtain ⟨d,hd,hL,hdR,herr⟩ := height_scales m R η hη
  obtain ⟨δ,T,hδ,hT,H⟩ := small_excess m hm R _ hR h₃
  refine ⟨min d δ,max (1/d) T,lt_min hd hδ,lt_of_lt_of_le hT (le_max_right _ _),?_⟩
  intro X _ k M hk a b o ha hb he
  let _ := M.connected
  let _ := M.charts
  let _ := M.smooth
  have hkd := hk.trans (min_le_left _ _)
  have hkr := (mul_le_mul_of_nonneg_right hkd (by positivity : 0 ≤ 2*R)).trans hdR
  have hex := H M.D M.complete M.intrinsic M.nonneg (hk.trans (min_le_right _ _)) M.ricci
    ((le_max_right _ _).trans ha) ((le_max_right _ _).trans hb) (he.trans_le (min_le_right _ _))
  obtain ⟨h,hc,hh,hbnd⟩ := M.exists_harmonic_height hm (by positivity) hL
    ((le_max_left _ _).trans ha) ((le_max_left _ _).trans hb) hkr h₃
  rw [show 2*R/2 = R by ring] at hh hbnd
  have hbound (x) (hx : x ∈ closedBall o R) : |h x - (dist o a - dist x a)| < η := by
    refine (hbnd x hx).trans_lt ?_
    rw [one_div_one_div]
    have hcc : 0 ≤ heightConstant m * (2*R)^2 :=
      mul_nonneg (heightConstant_pos m).le (sq_nonneg _)
    linarith only [hex x hx,herr,mul_le_mul_of_nonneg_left hkd hcc]
  refine ⟨h,hc,hh,fun x hx => (hbound x hx).trans_le (min_le_left _ _),?_⟩
  exact fun _ hx => M.gradientSq_bound hm hR
    (by linarith only [hkr,mul_nonneg M.nonneg hR.le]) hh (a := a)
    (fun y hy => (hbound y hy).trans_le (min_le_right _ _)) hx

end CheegerColding
