import PoincareLib.Geometry.Riemannian.Comparison.Laplacian.Distance
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition
import PoincareLib.Geometry.Riemannian.ScalarOperators.Extrema
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity
import PoincareLib.Geometry.Riemannian.ScalarOperators.Locality
import PoincareLib.Geometry.Manifold.ContDiff.Extension

/-!
# Testing harmonic functions against sums of distance quadratics

A distance to a remote point has a smooth upper support with unit gradient
and small Laplacian. Increasing scalar profiles preserve that support
inequality. The Laplacian chain rule then measures the second derivative
of each profile exactly, even for directions that are not orthogonal.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.CheegerColding

private def profile (A r c b t : ℝ) := c * (t / r - A)^2 + b * (t / r - A)

private theorem profile_deriv (A r c b t : ℝ) :
    deriv (profile A r c b) t = (2 * c * (t / r - A) + b) / r := by
  have h := ((hasDerivAt_id' t).div_const r).sub_const A
  convert (((h.pow 2).const_mul c).add (h.const_mul b)).deriv using 1
  · rfl
  · norm_num
    ring

private theorem profile_deriv₂ (A r c b t : ℝ) :
    deriv (deriv (profile A r c b)) t = 2 * c / r^2 := by
  rw [show deriv (profile A r c b) = _ from funext (profile_deriv A r c b)]
  have h := ((hasDerivAt_id' t).div_const r).sub_const A
  convert ((((h.const_mul (2 * c)).add_const b).div_const r)).deriv using 1
  ring

private theorem scaled_laplacian {m : ℕ} {A r c b t L : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hfar : A / 2 ≤ t / r)
    (hs : 0 < 2 * c * (t / r - A) + b) (hL : L ≤ 2 * (m : ℝ) / t) :
    r^2 * (deriv (profile A r c b) t * L + deriv (deriv (profile A r c b)) t) ≤
      2 * c + (2 * c * (t / r - A) + b) * (4 * (m : ℝ) / A) := by
  have ht : 0 < t := (mul_pos (half_pos hA) hr).trans_le ((le_div_iff₀ hr).mp hfar)
  have h₁ : r * L ≤ 4 * (m : ℝ) / A := by
    refine (mul_le_mul_of_nonneg_left hL hr.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ ht hA]
    nlinarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mp hfar)
      (Nat.cast_nonneg (α := ℝ) m)]
  rw [profile_deriv, profile_deriv₂]
  refine le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_of_nonneg_left h₁ hs.le) (2*c))
  field_simp
  ring

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

private theorem single_barrier (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ y (v : TangentSpace (𝓡 (m+1)) y), 0 ≤ D.ricci y v v)
    {p x : X} {A r c b : ℝ} (hA : 0 < A) (hr : 0 < r) (hfar : A/2 ≤ dist p x / r)
    (hs : 0 < 2*c*(dist p x/r - A) + b) :
    ∃ v : X → ℝ, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ v ∧
      v x = profile A r c b (dist p x) ∧
      (∀ᶠ y in 𝓝 x, profile A r c b (dist p y) ≤ v y) ∧
      r^2 * D.laplacian v x ≤ 2*c + (2*c*(dist p x/r - A) + b) * (4*(m:ℝ)/A) := by
  have hx : p ≠ x := dist_pos.mp
    ((mul_pos (half_pos hA) hr).trans_le ((le_div_iff₀ hr).mp hfar))
  obtain ⟨U, ρ, hU, hxU, hρ, hval, hle, hgrad, hlap⟩ :=
    g.exists_distance_laplacian_upper_support D hm hc (le_refl 0)
      (fun y v => by simpa using hRic y v) p x hx
  obtain ⟨F, hF, hgerm⟩ := Poincare.Manifold.exists_contMDiff_eq_near hU hρ hxU
  have hFx : F x = dist p x := hgerm.self_of_nhds.trans (hval.trans (hd p x).symm)
  have hgrad' : D.gradient F x = D.gradient ρ x := by
    unfold LeviCivitaData.gradient
    rw [Poincare.mvfderiv_eq_of_eventuallyEq hgerm]
  have hq : ContDiff ℝ ∞ (profile A r c b) := by unfold profile; fun_prop
  refine ⟨profile A r c b ∘ F, hq.contMDiff.comp hF, by simp only [Function.comp_apply, hFx], ?_, ?_⟩
  · have hcont : Continuous (fun y => c * ((F y / r - A) + (dist p y / r - A)) + b) := by
      have := hF.continuous
      fun_prop
    have hp : 0 < c * ((F x / r - A) + (dist p x / r - A)) + b := by
      rw [hFx]
      linarith only [hs]
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hp),
      hgerm, hU.mem_nhds hxU] with y hy he hyU
    change 0 < c * ((F y / r - A) + (dist p y / r - A)) + b at hy
    have hdf : dist p y ≤ F y := by rw [he, hd]; exact hle y hyU
    have hdt : dist p y / r - A ≤ F y / r - A := sub_le_sub (div_le_div_of_nonneg_right hdf hr.le) le_rfl
    unfold profile
    dsimp only [Function.comp_apply]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdt) hy.le]
  · rw [D.laplacian_comp hF hq, hgrad', hgrad, mul_one, hFx, D.laplacian_eq_of_eventuallyEq hgerm]
    exact scaled_laplacian hA hr hfar hs (by simpa only [hd, mul_zero, add_zero] using hlap)

omit [ConnectedSpace X] in
private theorem laplacian_sum (D : LeviCivitaData g) {ι : Type*} (s : Finset ι)
    {v : ι → X → ℝ} (h : ∀ j, ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ (v j)) (x : X) :
    D.laplacian (fun y => ∑ j ∈ s, v j y) x = ∑ j ∈ s, D.laplacian (v j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, LeviCivitaData.laplacian, LeviCivitaData.hessian,
        LeviCivitaData.hessianOnFields, mvfderiv_const, zero_apply, sub_self, Finset.sum_const_zero]
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [D.laplacian_add (h j) (ContMDiff.sum (fun i _ => h i)), ih]

/-- At a local upper contact with a sum of increasing distance quadratics,
the sum of second derivatives is nonnegative up to an explicit error from
the Ricci comparison bound. The radial distances use the scale of the
blow-down, so the error depends only on the poles' rescaled separation. -/
theorem distance_barrier {ι : Type*} [Fintype ι]
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hRic : ∀ y (v : TangentSpace (𝓡 (m+1)) y), 0 ≤ D.ricci y v v)
    {u : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u) (hΔ : ∀ y, D.laplacian u y = 0)
    {p : ι → X} {c b : ι → ℝ} {A r : ℝ} {x : X} (hA : 0 < A) (hr : 0 < r)
    (hfar : ∀ j, A/2 ≤ dist (p j) x / r)
    (hs : ∀ j, 0 < 2*c j*(dist (p j) x/r - A) + b j)
    (hmax : IsLocalMax (fun y => u y - ∑ j, (c j * (dist (p j) y/r - A)^2 +
      b j * (dist (p j) y/r - A))) x) :
    0 ≤ ∑ j, (2*c j + (2*c j*(dist (p j) x/r - A) + b j) * (4*(m:ℝ)/A)) := by
  choose v hv he hsup hΔv using fun j =>
    single_barrier D hm hc hd hRic hA hr (hfar j) (hs j)
  have hcontact : IsLocalMax (fun y => u y - ∑ j, v j y) x := by
    filter_upwards [hmax, eventually_all.mpr hsup] with y hy hy'
    simp only [he]
    exact (sub_le_sub_left (Finset.sum_le_sum fun j _ => hy' j) _).trans hy
  have hv' : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ j, v j y) :=
    ContMDiff.sum fun j _ => hv j
  have h := D.laplacian_nonpos_of_isLocalMax (hu.sub hv') hcontact
  rw [D.laplacian_sub hu hv', hΔ, laplacian_sum D Finset.univ hv, zero_sub, neg_nonpos] at h
  have hscaled := mul_nonneg (sq_nonneg r) h
  rw [Finset.mul_sum] at hscaled
  exact hscaled.trans (Finset.sum_le_sum fun j _ => hΔv j)

end KahlerRigidity.CheegerColding

