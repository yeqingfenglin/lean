import KahlerRigidity.UniformWeightCutoff

/-!
# Uniform estimate for the antiholomorphic differential of the cutoff

For real-valued data the sum of the squared real directional derivatives
in the complex plane is four times the squared norm of the antiholomorphic
differential evaluated on the real tangent vector. We bound it by the Levi
form after multiplication by the inverse weight. The control is uniform
as the smooth weights acquire a pole along the whole fiber. The inequality
remains valid in null directions of the Levi form.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "E" => Fin n → ℂ


open private inner_bound from KahlerRigidity.UniformWeight

def planeEnergy (ψ : X → ℝ) (x : X) (v : TangentSpace Iᵣ x) : ℝ :=
  (mvfderiv Iᵣ ψ x v)^2 + (mvfderiv Iᵣ ψ x (K.J x v))^2

theorem tuple_energy {F : X → E} (hF : HolomorphicTuple K F) (x : X)
    (v : TangentSpace Iᵣ x) :
    planeEnergy K (fun z => squareSum (F z)) x v ≤
      squareSum (F x) * (4 * squareSum (column F x v)) := by
  let A := ∑ j, conj (F x j) * column F x v j
  have hj : (∑ j, conj (F x j) * column F x (K.J x v) j) = Complex.I * A := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold column; rw [(hF j).2,mul_left_comm]
  calc
    _ = 4 * ‖A‖^2 := by
      unfold planeEnergy squareSum
      rw [(tuple_formula K hF Finset.univ x v).2.1,
        (tuple_formula K hF Finset.univ x (K.J x v)).2.1,hj,Complex.I_mul_re,
        ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      unfold A
      ring
    _ ≤ _ := by unfold A; linarith only [inner_bound (F x) (column F x v)]

theorem planeEnergy_comp {ψ s : X → ℝ} {x : X} {f : ℝ → ℝ}
    (he : ψ =ᶠ[𝓝 x] f ∘ s) (hs : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ s)
    (hf : ContDiff ℝ ∞ f) (v : TangentSpace Iᵣ x) :
    planeEnergy K ψ x v = deriv f (s x)^2 * planeEnergy K s x v := by
  have h (w : TangentSpace Iᵣ x) : mvfderiv Iᵣ ψ x w =
      deriv f (s x) * mvfderiv Iᵣ s x w := by
    have hd : DifferentiableAt ℝ f (s x) := hf.differentiable (by simp) _
    rw [Poincare.mvfderiv_eq_of_eventuallyEq he,
      mvfderiv_comp x hd.mdifferentiableAt ((hs x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply,mvfderiv,mfderiv_eq_fderiv]
    rw [hd.hasDerivAt.hasFDerivAt.fderiv]
    change mvfderiv Iᵣ s x w * deriv f (s x) = _
    exact mul_comm _ _
  unfold planeEnergy
  rw [h,h]
  ring

private theorem numerical_bound {a M s ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hs : s ∈ Icc a (2*a)) (b : ℕ) :
    M^2 * s * (1+s)^2 * ((1+s) * (ε+s)^b)⁻¹ ≤ M^2 * (2*a) * (1+2*a)^2 / a^b := by
  have hs' : 0 < s := ha.trans_le hs.1
  rw [← div_eq_mul_inv]
  apply div_le_div₀ (by positivity) _ (by positivity) _
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _))
      (pow_le_pow_left₀ (by positivity) (by linarith [hs.2]) _) (sq_nonneg _) (by positivity)
  · exact (pow_le_pow_left₀ ha.le (hs.1.trans (le_add_of_nonneg_left hε.le)) _).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hs'.le))

theorem energy_bound {F : X → E} (hF : HolomorphicTuple K F) {a : ℝ} (ha : 0 < a)
    {ψ : X → ℝ} (hψ : ∀ z, (∃ c, ψ =ᶠ[𝓝 z] fun _ => c) ∨
      (squareSum (F z) ∈ Icc a (2*a) ∧ ψ =ᶠ[𝓝 z] profile a ∘ (fun y => squareSum (F y))))
    (b : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ x v,
      planeEnergy K ψ x v * Real.exp (-potential F b ε x) ≤
        M * K.planeTrace (potential F b ε) x v := by
  obtain ⟨N,hN⟩ := (isCompact_Icc (a:=a) (b:=2*a)).exists_bound_of_continuousOn
    ((profile_smooth a).continuous_deriv (by simp)).continuousOn
  refine ⟨N^2 * (2*a) * (1+2*a)^2 / a^b,by positivity,fun ε hε x v => ?_⟩
  have ht := potential_psh K hF hε b x v
  rcases hψ x with ⟨c,hc⟩ | ⟨hx,he⟩
  · unfold planeEnergy
    rw [Poincare.mvfderiv_eq_of_eventuallyEq hc,mvfderiv_const]
    simp only [zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      add_zero,zero_mul]
    positivity
  let T := K.planeTrace (potential F b ε) x v
  let s := squareSum (F x)
  have hs : 0 < s := ha.trans_le hx.1
  have hb : deriv (profile a) s ^ 2 ≤ N^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hN s hx) 2
  have hu : 0 ≤ planeEnergy K (fun z => squareSum (F z)) x v :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : planeEnergy K ψ x v ≤ N^2 * s * (1+s)^2 * T := by
    rw [planeEnergy_comp K he (tuple_smooth K hF) (profile_smooth a) v]
    apply (mul_le_mul_of_nonneg_right hb hu).trans
    rw [mul_assoc (N^2 * s),mul_assoc (N^2)]
    exact mul_le_mul_of_nonneg_left ((tuple_energy K hF x v).trans
      (mul_le_mul_of_nonneg_left (potential_lower K hF hε b x v) hs.le)) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans
  rw [Real.exp_neg,exp_potential _ hε,mul_right_comm _ T]
  exact mul_le_mul_of_nonneg_right (numerical_bound (M := N) ha hε hx b) ht

theorem cutoff_estimate {F : X → E} (hF : HolomorphicTuple K F)
    (U : OpenPartialHomeomorph X E) (he : EqOn F U U.source) {x : X} (hx : x ∈ U.source) :
    ∃ ψ : X → ℝ, ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ ψ ∧
      HasCompactSupport ψ ∧ (∀ z, ψ z ∈ Icc (0:ℝ) 1) ∧
      (ψ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ y, F y = F x → y ≠ x → ψ =ᶠ[𝓝 y] fun _ => 0) ∧
      ∀ b : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ z v,
        planeEnergy K ψ z v * Real.exp (-potential (shift F (F x)) b ε z) ≤
          M * K.planeTrace (potential (shift F (F x)) b ε) z v := by
  obtain ⟨a,ψ,ha,hs,hc,hb,hx',hy,hψ⟩ := cutoff K hF U he hx
  exact ⟨ψ,hs,hc,hb,hx',hy,energy_bound K (shift_holomorphic K hF _) ha hψ⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
