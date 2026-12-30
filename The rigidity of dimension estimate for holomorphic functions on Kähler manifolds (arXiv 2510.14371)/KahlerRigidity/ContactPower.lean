import KahlerRigidity.ContactVanishing
import KahlerRigidity.ContactTangent

/-!
# Sharp power growth forces radial bisectional nullity

On the nonzero locus the normalized logarithm of the squared modulus is
pluriharmonic. We apply the contact principle to the closed equality set
of the original power bound, allowing zeros away from this set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)


private theorem power_log_eq (hd : 1 ≤ d) {r C : ℝ} (hr : 0 < r) (hC : 0 < C) :
    (2 * (d : ℝ))⁻¹ * (Real.log ((C * r ^ d) ^ 2) - Real.log (C ^ 2)) =
      Real.log r := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [Real.log_pow, Real.log_pow, Real.log_mul hC.ne' (pow_pos hr d).ne',
    Real.log_pow, Nat.cast_ofNat]
  field_simp
  ring

private theorem power_log_strict (hd : 1 ≤ d) (C : ℝ) :
    StrictMonoOn (fun r : ℝ =>
      (2 * (d : ℝ))⁻¹ * (Real.log (r ^ 2) - Real.log (C ^ 2))) (Ioi 0) := by
  intro x hx y _ hxy
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.log_lt_log
    (sq_pos_of_pos hx) (pow_lt_pow_left₀ hxy (le_of_lt hx) (by decide : 2 ≠ 0))) _)
    (by positivity)

omit [ConnectedSpace X] in
private theorem contact_log_trace {f : X → ℂ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hl : ∀ x w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w)
    (a b : ℝ) {x : X} (hx : 0 < ‖f x‖) :
    let F := fun y => a * (Real.log (‖f y‖^2) - b)
    SmoothGerm n F x ∧ ∀ v, K.planeTrace F x v = 0 := by
  let u (y : X) := (f y).re
  let v (y : X) := (f y).im
  let H (y : X) := u y * u y + v y * v y
  have hH : (fun y => ‖f y‖^2) = H := funext fun y => (Complex.normSq_eq_norm_sq _).symm
  have hp : 0 < H x := by rw [← hH]; exact sq_pos_of_pos hx
  obtain ⟨hu,hv⟩ := ParallelComplexStructure.smooth_parts hf
  have hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H := (hu.mul hu).add (hv.mul hv)
  have hlog : SmoothGerm n (Real.log ∘ H) x := by
    filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact (Real.contDiffAt_log.mpr (show 0 < H y from hy).ne').comp_contMDiffAt (hh y)
  have hcr := K.isCR_of_mvfderiv hf hl
  have hc : SmoothGerm n (fun _ => b) x := Eventually.of_forall fun _ => contMDiffAt_const
  have ha : SmoothGerm n (fun _ => a) x := Eventually.of_forall fun _ => contMDiffAt_const
  intro F
  have he : F = fun y => a * ((Real.log ∘ H) y - b) := by
    funext y
    dsimp only [F, Function.comp_apply]
    rw [← hH]
  rw [he]
  refine ⟨ha.mul (hlog.sub hc), fun w => ?_⟩
  have hz : K.planeTrace (Real.log ∘ H) x w = 0 := K.log_pair hu hv hcr hp w
  have hb : K.planeTrace (fun _ => b) x w = 0 := by
    simp [planeTrace,LeviCivitaData.hessian,LeviCivitaData.hessianOnFields,mvfderiv_const]
  change D.hessian _ x w w + D.hessian _ x (K.J x w) (K.J x w) = _
  rw [D.hessian_const_mul, D.hessian_const_mul, ← mul_add]
  exact mul_eq_zero_of_right a ((K.planeTrace_sub hlog hc w).trans (by rw [hz,hb,sub_zero]))

omit [ConnectedSpace X] in
theorem contact_of_power_bound {f : X → ℂ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hl : ∀ x w, mvfderiv (𝓡 n) f x (K.J x w) = Complex.I * mvfderiv (𝓡 n) f x w)
    (p : X) (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C) (hbound : ∀ y, ‖f y‖ ≤ C * dist p y ^ d) :
    K.ContactSet p (fun y => (2 * (d : ℝ))⁻¹ * (Real.log (‖f y‖^2) - Real.log (C ^ 2)))
      {x | ‖f x‖ = C * dist p x ^ d} := by
  let G := fun r : ℝ => (2 * (d : ℝ))⁻¹ * (Real.log (r^2) - Real.log (C ^ 2))
  have hd' : Continuous (fun y => dist p y) := continuous_const.dist continuous_id
  have hG : StrictMonoOn G (Ioi 0) := power_log_strict hd C
  have he (x : X) (hx : ‖f x‖ = C * dist p x ^ d) (hne : p ≠ x) :
      ∀ᶠ y in 𝓝 x, 0 < ‖f y‖ ∧ 0 < dist p y := by
    have hx' := dist_pos.mpr hne
    have hp : 0 < ‖f x‖ := by rw [hx]; positivity
    exact (hf.continuous.norm.continuousAt.eventually (lt_mem_nhds hp)).and
      (hd'.continuousAt.eventually (lt_mem_nhds hx'))
  constructor
  · exact isClosed_eq hf.continuous.norm (continuous_const.mul (hd'.pow _))
  · intro x hx hn
    change ‖f x‖ = C * dist p x ^ d at hx
    have hh := he x hx hn
    refine ⟨hn,(K.contact_log_trace hf hl _ _ hh.self_of_nhds.1).1, ?_,?_,?_⟩
    · rw [hx,power_log_eq hd (dist_pos.mpr hn) hC]
    · filter_upwards [hh] with y hy
      have hp := hy.2
      exact (hG.monotoneOn hy.1 (show 0 < C * dist p y ^ d by positivity) (hbound y)).trans_eq
        (power_log_eq hd hp hC)
    · filter_upwards [hh] with y hy
      exact (K.contact_log_trace hf hl _ _ hy.1).2
  · intro x hx hn
    filter_upwards [he x hx hn] with y hy
    intro heq
    have hp := hy.2
    exact hG.injOn hy.1 (show 0 < C * dist p y ^ d by positivity)
      (heq.trans (power_log_eq hd hp hC).symm)

variable {k : ℕ} [ChartedSpace (Fin k → ℂ) X] [IsManifold 𝓘(ℂ, Fin k → ℂ) 1 X]

/-- No auxiliary hypothesis on the extremal function or on the smoothness
of the distance is needed. -/
theorem contact_radius (ha : K.AtlasCompatible k) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hpos : 1 ≤ d) : K.ContactRadius k d := by
  intro p f C hf hC hbound x hpx heq w
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  exact (K.contact_of_power_bound hs hl p hpos hC hbound).vanish hc hd hb heq hpx w

end KahlerRigidity.Liu.ParallelComplexStructure
