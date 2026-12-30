import KahlerRigidity.UniformDynamicsLocal

/-!
# Global weighted transport from a proper subfamily

All the coordinates together give a closed embedding. An orbit in
the ambient product stays in the image for a closed set of times.
Local transport makes this set open.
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

open Topology

def evaluation (E : Set (X → ℂ)) (x : X) : E → ℂ := fun f => f.val x

structure System (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] (E : Set (X → ℂ)) (w : (X → ℂ) → ℝ)
    : Prop extends Coordinates n E where
  transport : LocalAction E w
  proper : ∃ (r : ℕ) (F : Fin r → E), (∀ i, 0 < w (F i).val) ∧ IsProperMap (tuple F)

namespace System

variable (S : System n E w)

include S in
theorem embedding : IsClosedEmbedding (evaluation E) := by
  obtain ⟨r,F,_,hF⟩ := S.proper
  have hc : Continuous (evaluation E) := continuous_pi fun f =>
    (S.hol _ f.property).continuous
  let P := fun z : E → ℂ => fun i => z (F i)
  have hp : Continuous P := continuous_pi fun i => continuous_apply (F i)
  have h := isProperMap_of_comp_of_t2 hc hp (show IsProperMap (P ∘ evaluation E) from hF)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    (fun x y he => S.separates _ _ fun f hf => congrFun he ⟨f,hf⟩) h.isClosedMap

include S in
theorem global_transport (x : X) (t : ℝ) :
    ∃ y : X, ∀ f ∈ E, f y = factor (w f) t * f x := by
  let z := fun t : ℝ => fun f : E => factor (w f.val) t * f.val x
  let T := z ⁻¹' range (evaluation E)
  have hc : Continuous z := continuous_pi fun f =>
    (continuous_iff_continuousAt.mpr fun t =>
      ((factor_deriv (w f.val) t).mul_const (f.val x)).continuousAt)
  have hclosed : IsClosed T := S.embedding.isClosed_range.preimage hc
  have hopen : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
    obtain ⟨y,hy⟩ := hs
    have hlim : Tendsto (fun r => r - s) (𝓝 s) (𝓝 0) := by
      simpa only [Pi.sub_apply,id_eq,sub_self] using! (continuousAt_id.sub continuousAt_const :
        ContinuousAt (fun r : ℝ => r - s) s).tendsto
    filter_upwards [hlim.eventually (S.transport y)] with r hr
    obtain ⟨a,ha⟩ := hr
    refine ⟨a,funext fun f => ?_⟩
    change f.val a = factor (w f.val) r * f.val x
    have hys : f.val y = factor (w f.val) s * f.val x := congrFun hy f
    rw [ha _ f.property,hys,←mul_assoc,←factor_add,sub_add_cancel]
  have hne : T.Nonempty := ⟨0,x,funext fun f => by simp [evaluation,z]⟩
  have hall := (isClopen_iff.mp (show IsClopen T from ⟨hclosed,hopen⟩)).resolve_left hne.ne_empty
  have ht : t ∈ T := hall.symm ▸ mem_univ t
  obtain ⟨y,hy⟩ := ht
  exact ⟨y,fun f hf => congrFun hy ⟨f,hf⟩⟩

def flow (t : ℝ) (x : X) : X := Classical.choose (S.global_transport x t)

theorem flow_apply (t : ℝ) (x : X) (f : X → ℂ) (hf : f ∈ E) :
    f (S.flow t x) = factor (w f) t * f x :=
  Classical.choose_spec (S.global_transport x t) f hf

theorem flow_tuple {r : ℕ} (F : Fin r → E) (t : ℝ) (x : X) :
    tuple F (S.flow t x) = scale F w t (tuple F x) :=
  funext fun i => S.flow_apply t x _ (F i).property

theorem flow_inverse (t : ℝ) (x : X) : S.flow t (S.flow (-t) x) = x := by
  apply S.separates
  intro f hf
  rw [S.flow_apply _ _ f hf,S.flow_apply _ _ f hf,←mul_assoc,factor_inverse,one_mul]

theorem continuous (t : ℝ) : Continuous (S.flow t) := by
  rw [S.embedding.isInducing.continuous_iff]
  have he : evaluation E ∘ S.flow t = fun x f => factor (w f.val) t * f.val x :=
    funext fun x => funext fun f => S.flow_apply _ _ _ f.property
  rw [he]
  exact continuous_pi fun f => continuous_const.mul (S.hol _ f.property).continuous

theorem holomorphic (t : ℝ) : MDifferentiable J J (S.flow t) := by
  intro x
  obtain ⟨F,hF⟩ := S.regular (S.flow t x)
  have hg := tuple_hol S.hol F
  obtain ⟨U,hu,he,hU⟩ := inverse_branch_of_regular hg hF
  rw [S.flow_tuple] at hU
  apply (hU.comp x (((scale_hol F w t) _).comp x (hg x))).congr_of_eventuallyEq
  filter_upwards [(S.continuous t).continuousAt.eventually_mem (U.open_source.mem_nhds hu)]
    with y hy
  change S.flow t y = U.symm (scale F w t (tuple F y))
  rw [←S.flow_tuple,he hy,U.left_inv hy]

end System

end KahlerRigidity.UniformDynamics
