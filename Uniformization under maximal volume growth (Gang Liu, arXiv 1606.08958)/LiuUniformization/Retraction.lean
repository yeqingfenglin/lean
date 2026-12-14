import KahlerRigidity.CheegerColding.ProperCoordinates

/-!
# Globalizing a local chart by a contracting action

The forward maps need only be injective and converge pointwise. Holomorphic
backward maps intertwining the coordinates give surjectivity and a
holomorphic inverse. The action parameter may be discrete.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Topology
open scoped Manifold Topology
open KahlerRigidity KahlerRigidity.CheegerColding
namespace LiuUniformization

abbrev Space (n : ℕ) := Fin n → ℂ

variable {n N : ℕ}

def scale (a : Space N) (k : ℕ) (z : Space N) : Space N :=
  fun j => (a j)^k * z j

theorem scale_holomorphic (a : Space N) (k : ℕ) :
    MDifferentiable 𝓘(ℂ, Space N) 𝓘(ℂ, Space N) (scale a k) :=
  by
  apply Differentiable.mdifferentiable
  apply differentiable_pi.mpr
  intro i
  exact (differentiable_const _).mul (differentiable_apply i)

theorem scale_limit {a : Space N} (ha : ∀ i, ‖a i‖ < 1) (z : Space N) :
    Tendsto (fun k => scale a k z) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  unfold scale
  simpa only [zero_mul, Pi.zero_apply] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (ha i)).mul_const (z i)

theorem scale_cancel {a : Space N} (ha : ∀ i, a i ≠ 0) (k : ℕ) (z : Space N) :
    scale (fun i => (a i)⁻¹) k (scale a k z) = z := by
  funext i
  simp only [scale, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (ha i))]

theorem scale_mem {S : Set (Space N)} {a : Space N}
    (hs : ∀ z ∈ S, (fun i => a i * z i) ∈ S) (k : ℕ) {z : Space N} (hz : z ∈ S) :
    scale a k z ∈ S := by
  induction k with
  | zero => unfold scale; simpa using hz
  | succ k ih =>
    unfold scale
    simpa only [scale, pow_succ', mul_assoc] using hs _ ih

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
local notation "Iₙ" => 𝓘(ℂ, Space n)

/-- A regular chart at the attracting point extends globally when its
components transform diagonally. -/
theorem global_chart_of_contraction
    {P : X → Space n} {o : X} (hp : MDifferentiable Iₙ Iₙ P)
    (hreg : o ∈ HolomorphicImage.regular P) (ho : P o = 0)
    {b : Space n} (hb : ∀ i, b i ≠ 0) (hlt : ∀ i, ‖b i‖ < 1)
    (G H : ℕ → X → X) (hinj : ∀ k, Function.Injective (G k))
    (hhol : ∀ k, MDifferentiable Iₙ Iₙ (H k))
    (hlim : ∀ x, Tendsto (fun k => G k x) atTop (𝓝 o))
    (hg : ∀ k x, P (G k x) = scale b k (P x))
    (hh : ∀ k x, P (H k x) = scale (fun i => (b i)⁻¹) k (P x)) :
    ∃ e : X ≃ Space n, (⇑e) = P ∧ MDifferentiable Iₙ Iₙ e.symm := by
  obtain ⟨U,hu,hU,_⟩ := inverse_branch_of_regular hp hreg
  have hi : Function.Injective P := by
    intro x y he
    obtain ⟨k,hx,hy⟩ := (((hlim x).eventually (U.open_source.eventually_mem hu)).and
      ((hlim y).eventually (U.open_source.eventually_mem hu))).exists
    apply hinj k
    apply U.injOn hx hy
    rw [← hU hx, ← hU hy, hg, hg, he]
  have hs : Function.Surjective P := by
    intro y
    have ht : Tendsto (fun k => scale b k y) atTop (𝓝 (P o)) := ho.symm ▸ scale_limit hlt y
    obtain ⟨k,x,_,hx⟩ := (ht.eventually
      (HolomorphicImage.image_mem_nhds hp hreg (U.open_source.mem_nhds hu))).exists
    exact ⟨H k x, by rw [hh, hx, scale_cancel hb]⟩
  let e := Equiv.ofBijective P ⟨hi,hs⟩
  have he (y) : P (e.symm y) = y := e.apply_symm_apply y
  refine ⟨e,rfl,fun y => ?_⟩
  obtain ⟨k,hk⟩ := ((hlim (e.symm y)).eventually
    ((HolomorphicImage.regular_open hp).eventually_mem hreg)).exists
  obtain ⟨V,hv,hV,hD⟩ := inverse_branch_of_regular hp hk
  have hky : P (G k (e.symm y)) = scale b k y := by rw [hg, he]
  have ht : scale b k y ∈ V.target := by rw [← hky, hV hv]; exact V.map_source hv
  rw [hky] at hD
  apply ((hhol k _).comp y (hD.comp y (scale_holomorphic b k y))).congr_of_eventuallyEq
  filter_upwards [((scale_holomorphic b k).continuous.continuousAt (x := y)).preimage_mem_nhds
    (V.open_target.mem_nhds ht)] with z hz
  apply hi
  simp only [Function.comp_apply, he, hh, hV (V.map_target hz), V.right_inv hz, scale_cancel hb]

end LiuUniformization

