import KahlerRigidity.LiuLog
import KahlerRigidity.LiuAnnulus
import KahlerRigidity.LiuMaximum

/-! # The holomorphic maximum test against a smooth upper support -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Real PoincareMT
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X]

section RadialTest

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] {g : RiemannianMetric n X}
  {D : LeviCivitaData g}

/-- Shifted distance is replaced by an upper support. Its logarithm has
strictly negative trace on the chosen complex line, whereas the logarithm
of the squared modulus of a holomorphic function has zero trace. -/
theorem ParallelComplexStructure.no_shifted_max_on (K : ParallelComplexStructure D)
    {f : X → ℂ} {Ω : Set X} (hΩ : IsOpen Ω)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ f Ω)
    (hlin : ∀ y ∈ Ω, ∀ w, mvfderiv (𝓡 n) f y (K.J y w) =
      Complex.I * mvfderiv (𝓡 n) f y w)
    {p x : X} {b ε : ℝ} (hxΩ : x ∈ Ω) (hne : f x ≠ 0) (hb : 0 < b) (hx : ε < dist p x)
    {U : Set X} {ρ : X → ℝ} {V : TangentSpace (𝓡 n) x}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hρ : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U)
    (htouch : ρ x = dist p x - ε)
    (hupper : ∀ y ∈ U, dist p y - ε ≤ ρ y)
    (hneg : D.hessian (Real.log ∘ ρ) x V V +
        D.hessian (Real.log ∘ ρ) x (K.J x V) (K.J x V) < 0) :
    ¬ IsLocalMax (fun y => log (‖f y‖ ^ 2) + (-2 * b) * log (dist p y - ε)) x := by
  intro hm
  let u := fun y => (f y).re
  let v := fun y => (f y).im
  let F := fun y => u y * u y + v y * v y
  have he (y : X) : F y = ‖f y‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hpos : 0 < F x := by rw [he]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨hu,hv⟩ := ParallelComplexStructure.smooth_parts_on hf
  have hcr := K.isCR_of_mvfderiv_on hΩ hf hlin
  have hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F Ω := (hu.mul hu).add (hv.mul hv)
  have hp : 0 < ρ x := by rw [htouch]; exact sub_pos.mpr hx
  apply no_log_contact_on D (hΩ.inter hU) ⟨hxΩ,hxU⟩ (hF.mono Set.inter_subset_left)
    hpos (hρ.mono Set.inter_subset_right) hp V (K.J x V)
    (K.log_pair_on hΩ hu hv hcr hxΩ hpos V) hneg hb
  have hd : ContinuousAt (fun z => dist p z) x := continuousAt_const.dist continuousAt_id
  filter_upwards [hm, hU.mem_nhds hxU, hd.eventually (lt_mem_nhds hx)] with y hy hyU hyε
  rw [he y, he x, htouch]
  exact (add_le_add le_rfl (mul_le_mul_of_nonpos_left
    (log_le_log (sub_pos.mpr hyε) (hupper y hyU)) (by linarith : -2*b ≤ 0))).trans hy

/-- The global contact test is the open-domain result on the whole manifold. -/
theorem ParallelComplexStructure.no_shifted_max (K : ParallelComplexStructure D)
    {f : X → ℂ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hlin : ∀ y w, mvfderiv (𝓡 n) f y (K.J y w) = Complex.I * mvfderiv (𝓡 n) f y w)
    {p x : X} {b ε : ℝ} (hne : f x ≠ 0) (hb : 0 < b) (hx : ε < dist p x)
    {U : Set X} {ρ : X → ℝ} {V : TangentSpace (𝓡 n) x}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hρ : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U)
    (htouch : ρ x = dist p x - ε)
    (hupper : ∀ y ∈ U, dist p y - ε ≤ ρ y)
    (hneg : D.hessian (Real.log ∘ ρ) x V V +
        D.hessian (Real.log ∘ ρ) x (K.J x V) (K.J x V) < 0) :
    ¬ IsLocalMax (fun y => log (‖f y‖ ^ 2) + (-2 * b) * log (dist p y - ε)) x :=
  K.no_shifted_max_on isOpen_univ hf.contMDiffOn (fun y _ => hlin y) (Set.mem_univ x)
    hne hb hx hU hxU hρ htouch hupper hneg

end RadialTest

/-- Assemble the full annular comparison, including decreasing barriers.
Noncompactness is used to control the maximum on the outer metric sphere. -/
theorem threeCircle_of_strict {d : ℕ} [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [ProperSpace X] [PreconnectedSpace X]
    [NoncompactSpace X] (p : X)
    (h : ∀ f ∈ holomorphicAlgebra d (X := X), StrictTest p f) :
    ThreeCircle p (holomorphicAlgebra d) := by
  intro f hf a b r R ha hr hrR hi ho
  rcases le_or_gt b 0 with hb|hb
  · exact annulus_nonpos p hf ha hb hr hrR ho
  · exact annulus_pos (MDifferentiable.continuous hf) (h f hf) ha hb hr hrR hi ho

end KahlerRigidity.Liu
