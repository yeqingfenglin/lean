import KahlerRigidity.UniformDynamicsAttractor

/-!
# A global eigenfunction chart

Choose a regular tuple at the common attracting point. Injectivity,
surjectivity and the local inverse at every image point follow by
transporting to its chart domain for a sufficiently negative time.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology ContDiff Manifold

namespace KahlerRigidity.UniformDynamics

open CheegerColding CheegerColding.HolomorphicImage

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {E : Set (X → ℂ)} {w : (X → ℂ) → ℝ}

local notation "A" => (Fin n → ℂ)
local notation "J" => 𝓘(ℂ, Fin n → ℂ)
local notation "C" => 𝓘(ℂ,ℂ)

namespace System

theorem uniformization (S : System n E w) (hl : Liouville E) (p : X) :
    BiholomorphicToSpace n X := by
  obtain ⟨q,hq⟩ := S.attractor hl p
  obtain ⟨F,hF⟩ := S.regular q
  have hpos := S.regular_positive hl hF
  have hg := tuple_hol S.hol F
  have hzero : tuple F q = 0 := by
    have h := (hg.continuous.tendsto q).comp (hq q)
    simp only [Function.comp_def,S.flow_tuple] at h
    exact tendsto_nhds_unique h (scale_limit F hpos (tuple F q))
  obtain ⟨U,hU,he,-⟩ := inverse_branch_of_regular hg hF
  have hu : U q = 0 := (he hU).symm.trans hzero
  have h₀ : 0 ∈ U.target := hu ▸ U.map_source hU
  have h₁ : U.symm 0 = q := by rw [←hu,U.left_inv hU]
  have hinj : Function.Injective (tuple F) := by
    intro x y hxy
    obtain ⟨t,hx,hy⟩ := (((hq x).eventually_mem (U.open_source.mem_nhds hU)).and
      ((hq y).eventually_mem (U.open_source.mem_nhds hU))).exists
    have ht : S.flow t x = S.flow t y := by
      refine U.injOn hx hy ?_
      rw [←he hx,←he hy,S.flow_tuple,S.flow_tuple,hxy]
    have hinv (a : X) : S.flow (-t) (S.flow t a) = a := by
      simpa only [neg_neg] using S.flow_inverse (-t) a
    simpa only [hinv] using congrArg (S.flow (-t)) ht
  have hbranch (z : A) : ∃ t : ℝ, scale F w t z ∈ U.target ∧
      U.symm (scale F w t z) ∈ regular (tuple F) := by
    have h := (U.symm.continuousAt h₀).tendsto.comp (scale_limit F hpos z)
    rw [h₁] at h
    exact (((scale_limit F hpos z).eventually_mem (U.open_target.mem_nhds h₀)).and
      (h.eventually_mem ((regular_open hg).mem_nhds hF))).exists
  have hright (z : A) (t : ℝ) (hz : scale F w t z ∈ U.target) :
      tuple F (S.flow (-t) (U.symm (scale F w t z))) = z := by
    rw [S.flow_tuple,he (U.map_target hz),U.right_inv hz]
    simpa only [neg_neg] using scale_inverse F w (-t) z
  have hsur : Function.Surjective (tuple F) := by
    intro z
    obtain ⟨t,ht,_⟩ := hbranch z
    exact ⟨_,hright z t ht⟩
  let e := Equiv.ofBijective (tuple F) ⟨hinj,hsur⟩
  refine ⟨e,hg,fun z => ?_⟩
  obtain ⟨t,ht,hr⟩ := hbranch z
  have hs := scale_hol F w t
  have hU' := inverse_regular hg U he ht hr
  refine (((S.holomorphic (-t)) _).comp z (hU'.comp z (hs z))).congr_of_eventuallyEq ?_
  filter_upwards [(hs z).continuousAt.eventually_mem (U.open_target.mem_nhds ht)] with y hy
  exact hinj ((e.apply_symm_apply y).trans (hright y t hy).symm)

end System

end KahlerRigidity.UniformDynamics
