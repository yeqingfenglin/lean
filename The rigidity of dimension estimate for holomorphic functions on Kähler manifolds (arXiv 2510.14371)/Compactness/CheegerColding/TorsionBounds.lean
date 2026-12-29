import CheegerColding.TorsionMaximum
import CheegerColding.QuadraticSupport

/-!
# Comparison with the radial quadratic profile

On a domain sandwiched between two balls, the maximum principle
gives a global height bound and a one-sided approximation whose error
vanishes with the thickness of the shell and the curvature parameter.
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
  {Ω : Set X} {w : X → ℝ}

def torsionLoss (m : ℕ) (R k a : ℝ) :=
  2*R*a + (k+a)*R*torsionBound m R

theorem torsion_bounds (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hRic : ∀ x v, -(m:ℝ)*k^2*g.inner x v v ≤ D.ricci x v v)
    {o p : X} {R a : ℝ} (hR : 0 < R) (hp : 3*R ≤ dist p o) (ha : 0 < a) (ha' : 2*a ≤ R)
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) (hin : closedBall o (R-a) ⊆ Ω)
    (hout : closure Ω ⊆ ball o R)
    (hw : Continuous w) (hs : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ w Ω)
    (hl : ∀ y ∈ Ω, D.laplacian w y = -((m:ℝ)+1)) (hz : ∀ y ∉ Ω, w y = 0) :
    (∀ x, 0 ≤ w x ∧ w x ≤ torsionBound m R) ∧
      ∀ x, (R^2 - (dist o x)^2)/2 - torsionLoss m R k a ≤ w x := by
  obtain ⟨b,hb,hbnd,hbar⟩ := torsion_barrier D hm hc hd hk hk' hRic hR hp
  have hpos := torsion_nonneg D hΩ hΩc hw hs hl hz
  have hm' := Nat.cast_nonneg (α := ℝ) m
  have ht := torsionBound_pos m hR
  constructor
  · intro x
    refine ⟨hpos x,?_⟩
    by_cases hx : x ∈ Ω
    · apply (le_add_of_nonneg_right (hbnd x).1).trans
      apply bound_of_positive_lower_support D hΩ hΩc (u := fun y => w y + b y)
        (hw.add hb) _ _ x (subset_closure hx)
      · intro y hy
        rw [frontier,hΩ.interior_eq] at hy
        rw [hz y hy.2,zero_add]
        exact (hbnd y).2
      · intro y hy
        obtain ⟨H,hH,he⟩ := Poincare.Manifold.exists_contMDiff_eq_near hΩ hs hy
        obtain ⟨B,hB,hBe,hB',hBl⟩ := hbar y (hout (subset_closure hy))
        refine ⟨fun z => H z + B z,hH.add hB,by simp only [he.self_of_nhds,hBe],?_,?_⟩
        · filter_upwards [he,hB'] with z hz hz'
          simp only [hz]
          exact add_le_add le_rfl hz'
        · rw [D.laplacian_add hH hB,D.laplacian_eq_of_eventuallyEq he,hl y hy]
          linarith only [hBl]
    · rw [hz x hx]
      exact ht.le
  let t := (k+a)*R
  let Q := fun x => truncatedSquare a (dist o x)
  have hQ : Continuous Q := by unfold Q truncatedSquare; fun_prop
  have ht₀ : 0 < t := by unfold t; positivity
  have hfr (y : X) (hy : y ∉ Ω) : (R-2*a)^2/2 ≤ Q y := by
    have h : R-a ≤ dist o y := by
      rw [dist_comm]
      exact le_of_not_gt fun hn => hy (hin (mem_closedBall.mpr hn.le))
    unfold Q truncatedSquare
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (by linarith [le_max_right a (dist o y)]) _) (by norm_num)
  have hu (x : X) : (-1:ℝ)*w x - Q x + t*b x ≤ -(R-2*a)^2/2 + t*torsionBound m R := by
    have hbd (y : X) (hy : y ∉ Ω) :
        (-1:ℝ)*w y - Q y + t*b y ≤ -(R-2*a)^2/2 + t*torsionBound m R := by
      rw [hz y hy]
      linarith only [hfr y hy,mul_le_mul_of_nonneg_left (hbnd y).2 ht₀.le]
    by_cases hx : x ∈ Ω
    · apply bound_of_positive_lower_support D hΩ hΩc
        (u := fun y => (-1:ℝ)*w y - Q y + t*b y)
        (((continuous_const.mul hw).sub hQ).add (continuous_const.mul hb))
        _ _ x (subset_closure hx)
      · intro y hy
        rw [frontier,hΩ.interior_eq] at hy
        exact hbd y hy.2
      · intro y hy
        obtain ⟨H,hH,he⟩ := Poincare.Manifold.exists_contMDiff_eq_near hΩ hs hy
        obtain ⟨B,hB,hBe,hB',hBl⟩ := hbar y (hout (subset_closure hy))
        obtain ⟨F,hF,hFe,hF',hFl⟩ := truncatedSquare_support D hm hc hd hk hRic ha
          (hout (subset_closure hy))
        have hH' : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ (fun z => (-1:ℝ)*H z) :=
          contMDiff_const.mul hH
        have hB'' : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ (fun z => t*B z) :=
          contMDiff_const.mul hB
        refine ⟨fun z => (-1:ℝ)*H z - F z + t*B z,(hH'.sub hF).add hB'',
          by simp only [he.self_of_nhds,hFe,hBe,Q],?_,?_⟩
        · filter_upwards [he,hB',hF'] with z hz hzb hzf
          simp only [hz]
          exact add_le_add (sub_le_sub_left hzf _) (mul_le_mul_of_nonneg_left hzb ht₀.le)
        · rw [D.laplacian_add (hH'.sub hF) hB'',D.laplacian_sub hH' hF,
            D.laplacian_const_mul,D.laplacian_const_mul,D.laplacian_eq_of_eventuallyEq he,hl y hy]
          have hlt := mul_le_mul_of_nonneg_left hBl ht₀.le
          unfold t at hlt ⊢
          linarith only [hFl,hlt,mul_pos ha hR,mul_nonneg hk hR.le,
            mul_nonneg (mul_nonneg hm' ha.le) hR.le]
    · exact hbd x hx
  intro x
  have h := hu x
  have h' := mul_nonneg ht₀.le (hbnd x).1
  unfold torsionLoss
  unfold t Q at h
  unfold t at h'
  linarith only [h,h',truncatedSquare_upper ha.le (dist_nonneg (x := o) (y := x)),sq_nonneg a]

end CheegerColding
