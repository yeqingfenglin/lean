import CheegerColding.HarmonicHeightBarrier

/-!
# Pointwise upper supports for a truncated squared distance

Truncation at a positive radius avoids a regularity assumption at the
center. The trace bound approaches the dimension as curvature and
the support error tend to zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

def truncatedSquare (a r : ℝ) : ℝ := (max a r - a)^2 / 2

theorem truncatedSquare_upper {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    truncatedSquare a r ≤ r^2/2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left a r))
  rw [sub_le_iff_le_add]
  exact max_le (le_add_of_nonneg_left hr) (le_add_of_nonneg_right ha)

theorem truncatedSquare_support (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o x : X} {R a : ℝ} (ha : 0 < a) (hx : x ∈ ball o R) :
    ∃ F : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F ∧
      F x = truncatedSquare a (dist o x) ∧ (∀ᶠ y in 𝓝 x, truncatedSquare a (dist o y) ≤ F y) ∧
      D.laplacian F x ≤ (m:ℝ)+1 + (m*k+a)*R := by
  have hr : dist o x < R := by rwa [dist_comm,← mem_ball]
  have hR := dist_nonneg.trans_lt hr
  rcases lt_or_ge (dist o x) a with h|h
  · refine ⟨fun _ => 0,contMDiff_const,by simp [truncatedSquare,max_eq_left h.le],?_,?_⟩
    · filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
        (gt_mem_nhds h)] with y hy
      simp [truncatedSquare,max_eq_left (show dist o y ≤ a from le_of_lt hy)]
    · have hl : D.laplacian (fun _ => 0) x = 0 := by
        simpa using D.laplacian_const_mul 0 (fun _ => (0:ℝ)) x
      rw [hl]
      positivity
  have hp := ha.trans_le h
  obtain ⟨F,hF,he,hup,hg,hl⟩ := distance_support D hm hc hd hk hRic o x (dist_pos.mp hp) ha
  let f := fun r : ℝ => (r-a)^2 / 2
  have hs : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hd' : deriv f = fun r => r-a := by
    ext t
    have ht := (((hasDerivAt_id' t).sub_const a).pow 2).div_const 2
    exact ht.deriv.trans (by norm_num)
  have hdd : deriv (deriv f) (F x) = 1 := by rw [hd']; simp
  refine ⟨f ∘ F,hs.contMDiff.comp hF,by simp [f,he,truncatedSquare,max_eq_right h],?_,?_⟩
  · filter_upwards [hup] with y hy
    unfold truncatedSquare
    rw [Function.comp_apply]
    rcases le_total (dist o y) a with ht|ht
    · rw [max_eq_left ht,sub_self]
      unfold f
      norm_num
      positivity
    · rw [max_eq_right ht]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr ht) (sub_le_sub_right hy a) _) (by norm_num)
  · rw [D.laplacian_comp hF hs,hdd,hd',he,hg]
    have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right (sub_le_self (dist o x) ha.le)
      (show 0 ≤ (m:ℝ)/dist o x + m*k+a by positivity)
    have he' : dist o x * ((m:ℝ)/dist o x) = m := mul_div_cancel₀ _ hp.ne'
    linarith only [h₁,h₂,he',mul_le_mul_of_nonneg_left hr.le (show 0 ≤ (m:ℝ)*k+a by positivity)]

end CheegerColding
