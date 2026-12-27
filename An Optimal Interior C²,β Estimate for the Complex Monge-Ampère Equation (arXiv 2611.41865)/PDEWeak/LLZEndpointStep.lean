import PDEWeak.LLZEndpointCoordinates
import PDEWeak.LLZEndpointEquation
import PDEWeak.LLZEndpointCampanato
import PDEWeak.LLZPoissonEllipsoid

/-!
# One Hölder improvement by the frozen linear equation

Subtract the quadratic term at the centre of each ball and work in
coordinates for the adjugate matrix there. The source of the resulting
Poisson equation vanishes to order min(2γ, β). Quadratic approximation
and Campanato's criterion give precisely this exponent for the Hessian.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
open Metric Set InteriorCMA Laplacian
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak.Endpoint
open Campanato

variable {β γ a m L U D B C s S : ℝ}

theorem weaken_rpow {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 < a) (hab : a ≤ β) : d ^ β ≤ d ^ a :=
  Real.rpow_le_rpow_of_exponent_ge_of_imp hd hd' hab
    (fun _ hb => ((ha.trans_le hab).ne' hb).elim)

private theorem source_bound {d t e q : ℝ}
    (hL : 0 ≤ L) (hD : 0 < D) (hC : 0 < C) (ha : 0 < a)
    (haβ : a ≤ β) (haγ : a ≤ 2*γ) (hγ : 0 < γ) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ht : |t| ≤ L*d^β) (he : |t-e| ≤ C*q^2) (hq : 0 ≤ q) (hq' : q ≤ D*d^γ) :
    |4*e| ≤ 4*(L+C*D^2)*d^a := by
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (weaken_rpow hd hd' ha haβ) hL)
  have he' : |t-e| ≤ C*D^2*d^a := by
    refine he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2) hC.le).trans ?_)
    rw [mul_pow, ← mul_assoc, sq (d^γ), ← Real.rpow_add_of_nonneg hd hγ.le hγ.le, ← two_mul]
    exact mul_le_mul_of_nonneg_left (weaken_rpow hd hd' ha haγ) (by positivity)
  have hh := (abs_sub t (t-e)).trans (add_le_add ht' he')
  rw [sub_sub_cancel, ← add_mul] at hh
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 4 by norm_num), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

section Quadratic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quad (H : Hess E) (x y : E) := poly 0 0 H (y-x)

theorem quad_smooth (H : Hess E) (x : E) : ContDiff ℝ 2 (quad H x) := by
  have h : ContDiff ℝ 2 (fun y : E => y-x) := contDiff_id.sub contDiff_const
  unfold quad
  simp only [poly,zero_apply,zero_add]
  exact contDiff_const.mul ((H.contDiff.comp h).clm_apply h)

theorem quad_bound {H : Hess E} (hH : ‖H‖ ≤ B) {y x : E} (hd : dist y x ≤ 1) :
    |quad H x y| ≤ B := by
  have h : ‖y-x‖^2 ≤ 1 := by
    rw [← dist_eq_norm]
    exact pow_le_one₀ dist_nonneg hd
  simp only [quad,poly,zero_apply,zero_add,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1/2:ℝ)| ≤ 1)).trans ?_
  exact (eval_norm_bound H _).trans ((mul_le_of_le_one_right (norm_nonneg H) h).trans hH)

theorem add_back {v : E → ℝ} {x : E} {r K : ℝ} {H : Hess E}
    (hs : ∀ a b, H a b = H b a) (h : Approx (v - quad H x) x r K) :
    Approx v x r K := by
  obtain ⟨c,L,P,hP,h⟩ := h
  refine ⟨c,L,P+H,fun a b => by simp only [add_apply,hP a b,hs a b],?_⟩
  intro y hy
  have he : v y - poly c L (P+H) (y-x) =
      (v - quad H x) y - poly c L P (y-x) := by
    simp only [Pi.sub_apply,quad,poly,zero_apply,add_apply]
    ring
  rw [he]
  exact h y hy

end Quadratic

variable {n : ℕ} {o : ComplexModel n} {u : ComplexModel n → ℝ}
local notation "X" => ComplexModel n

private theorem Chart.subtract_quad {A : X ≃L[ℝ] X} {H : Bilinear n} (hA : Chart H A)
    (hs : ∀ a b, H a b = H b a) {x y : X} (hu : ContDiffAt ℝ 2 u (x + A y)) :
    Δ (fun z => (u - quad H x) (x + A z)) y =
    4 * fderiv ℝ density H (fderiv ℝ (fderiv ℝ u) (x + A y) - H) := by
  have hc : ContDiffAt ℝ 2 (fun z => x + A z) y :=
    contDiffAt_const.add A.contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ 2 (fun z => u (x + A z)) y := hu.comp y hc
  have h₂ : ContDiffAt ℝ 2 (fun z => quad H x (x + A z)) y :=
    (quad_smooth H x).contDiffAt.comp y hc
  change Δ ((fun z => u (x + A z)) - (fun z => quad H x (x + A z))) y = _
  rw [h₁.laplacian_sub h₂, hA _ _ _ hu, hA _ _ _ (quad_smooth H x).contDiffAt,
    map_sub (fderiv ℝ density H) (fderiv ℝ (fderiv ℝ u) (x + A y)) H, mul_sub]
  unfold quad
  rw [poly_hessian _ _ _ _ hs]

theorem improve (o : X) (hn : 0 < n) (hβ1 : β < 1) (hγ : 0 < γ)
    (ha : 0 < a) (haβ : a ≤ β) (haγ : a ≤ 2*γ)
    (hm : 0 < m) (hL : 0 ≤ L) (hU : 0 ≤ U) (hB : 0 ≤ B) (hD : 0 < D)
    (hs : 1 ≤ s) (hsS : s < S) (hS : S ≤ 9/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : X → ℝ, Equation u o β m L U B →
      Seminorm u o S γ D → Seminorm u o s a C := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let R := S-s
  have hR : 0 < R := sub_pos.mpr hsS
  have hR' : R ≤ 1 := by unfold R; linarith
  obtain ⟨K,hK,hcoord⟩ := uniform_chart n B hm
  obtain ⟨C,hC,herr⟩ := smooth_remainder (density_smooth n) hB
  obtain ⟨P,hP,hpoisson⟩ := poisson_approx_ellipsoid_local X ha (haβ.trans_lt hβ1) hK
  let M := (U+B)/R^(2+a) + 4*(L+C*D^2)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨T,hT,hcamp⟩ := of_approx_radius o (zero_lt_one.trans_le hs) ha (mul_pos hP hM) hR
  refine ⟨T,hT,?_⟩
  intro u hu hh
  apply hcamp u
  intro x hx r hr hrR
  have hsub : closedBall x R ⊆ ball o S := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z x o).trans_lt
      ((add_lt_add_of_le_of_lt (mem_closedBall.mp hz) (mem_ball.mp hx)).trans_eq
        (sub_add_cancel S s)))
  have hsub' : ball o S ⊆ ball o (9/8) := ball_subset_ball hS
  have hx' := ball_subset_ball hsS.le hx
  have hx'' := hsub' hx'
  let H := fderiv ℝ (fderiv ℝ u) x
  have hH : ∀ a b, H a b = H b a :=
    (hu.smooth.contDiffAt (isOpen_ball.mem_nhds hx'')).isSymmSndFDerivAt (by simp)
  obtain ⟨A,hA,hA',hA''⟩ := hcoord H (hu.hessian x hx'') (hu.positive x hx'') (hu.lower x hx'')
  apply add_back hH
  refine hpoisson x R hR A hA' hA'' (u - quad H x) ?_ ?_ M hM.le ?_ ?_ r hr hrR
  · intro z hz
    exact (hu.smooth.contDiffAt (isOpen_ball.mem_nhds
      (hsub' (hsub (ball_subset_closedBall hz))))).sub (quad_smooth H x).contDiffAt
  · exact (hu.smooth.continuousOn.mono (hsub.trans hsub')).sub
      (quad_smooth H x).continuous.continuousOn
  · intro z hz
    have hd := (mem_closedBall.mp hz).trans hR'
    apply (abs_sub _ _).trans
    apply (add_le_add (hu.bound z (hsub' (hsub hz))) (quad_bound (hu.hessian x hx'') hd)).trans
    exact (div_le_iff₀ (by positivity : 0 < R^(2+a))).mp
      (le_add_of_nonneg_right (by positivity))
  intro z hz
  have hy := hsub (ball_subset_closedBall hz)
  have hy' := hsub' hy
  rw [hA.subtract_quad hH (hu.smooth.contDiffAt (isOpen_ball.mem_nhds hy'))]
  have hd := (mem_ball.mp hz).le.trans hR'
  have h := source_bound hL hD hC ha haβ haγ hγ dist_nonneg hd
    (hu.holder x hx'' _ hy') (herr _ _ (hu.hessian x hx'') (hu.hessian _ hy'))
    (norm_nonneg (fderiv ℝ (fderiv ℝ u) (x + A z) - H)) (hh x hx' _ hy)
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

end PDEWeak.Endpoint
