import KahlerRigidity.UniformDynamicsGlobal

/-!
# A common limit for the contracting flow

The positive proper coordinates place each contracting orbit in one
fixed compact set for all sufficiently negative times. A coordinate
of nonpositive weight is then bounded on the entire space. Liouville
constancy for bounded members of the family gives a universal limit.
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

def Liouville (E : Set (X → ℂ)) : Prop :=
  ∀ f ∈ E, (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) → ∀ x y, f x = f y

omit [IsManifold J 1 X] [ChartedSpace (Fin n → ℂ) X] [MetricSpace X] in
theorem scale_limit (F : Fin n → E) (h : ∀ i, 0 < w (F i).val) (z : A) :
    Tendsto (fun t => scale F w t z) atBot (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [zero_mul] using! (factor_limit (h i)).mul_const (z i)

namespace System

variable (S : System n E w)

theorem eventually_compact :
    ∃ U : Set X, IsCompact U ∧ ∀ x : X, ∀ᶠ t : ℝ in atBot, S.flow t x ∈ U := by
  obtain ⟨r,F,hpos,hproper⟩ := S.proper
  refine ⟨_,hproper.isCompact_preimage (isCompact_closedBall 0 1),fun x => ?_⟩
  have hh := scale_limit F hpos (tuple F x)
  filter_upwards [hh.eventually_mem (Metric.closedBall_mem_nhds 0 one_pos)] with t ht
  rwa [mem_preimage,S.flow_tuple]

include S in
theorem nonpositive_constant (hl : Liouville E) {f : X → ℂ} (hf : f ∈ E)
    (h : w f ≤ 0) (x y : X) : f x = f y := by
  obtain ⟨U,hU,hU'⟩ := S.eventually_compact
  obtain ⟨M,hM⟩ := hU.exists_bound_of_continuousOn (S.hol f hf).continuous.continuousOn
  refine hl f hf ⟨M,fun z => ?_⟩ x y
  obtain ⟨t,ht,hz⟩ := ((eventually_le_atBot (0:ℝ)).and (hU' z)).exists
  have hh := hM _ hz
  rw [S.flow_apply _ _ f hf,norm_mul,factor,Complex.norm_real,Real.norm_of_nonneg
    (Real.exp_pos _).le] at hh
  exact (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos h ht))).trans hh

theorem attractor (hl : Liouville E) (p : X) :
    ∃ y : X, ∀ x : X, Tendsto (fun t => S.flow t x) atBot (𝓝 y) := by
  let L := fun f : E => if 0 < w f.val then (0:ℂ) else f.val p
  have ht (x : X) : Tendsto (fun t => evaluation E (S.flow t x)) atBot (𝓝 L) := by
    apply tendsto_pi_nhds.mpr
    intro f
    change Tendsto (fun t => f.val (S.flow t x)) atBot (𝓝 (L f))
    by_cases h : 0 < w f.val
    · simp_rw [S.flow_apply _ _ f.val f.property]
      simpa only [L,if_pos h,zero_mul] using (factor_limit h).mul_const (f.val x)
    · have he : (fun t => f.val (S.flow t x)) = fun _ => f.val p :=
        funext fun _ => S.nonpositive_constant hl f.property (le_of_not_gt h) _ _
      rw [he,show L f = f.val p from if_neg h]
      exact tendsto_const_nhds
  have hmem : L ∈ range (evaluation E) := S.embedding.isClosed_range.mem_of_tendsto
    (ht p) (Eventually.of_forall fun _ => mem_range_self _)
  obtain ⟨y,hy⟩ := hmem
  refine ⟨y,fun x => S.embedding.isInducing.tendsto_nhds_iff.mpr ?_⟩
  rw [hy]
  exact ht x

include S in
theorem regular_positive (hl : Liouville E) {F : Fin n → E} {q : X}
    (hq : q ∈ regular (tuple F)) (i : Fin n) : 0 < w (F i).val := by
  by_contra! h
  have he : (fun z => tuple F z i) = fun _ => (F i).val q :=
    funext fun z => S.nonpositive_constant hl (F i).property h z q
  have ht : (mfderiv J J (tuple F) q).IsInvertible := hq
  obtain ⟨v,hv⟩ := ht.surjective (fun _ => (1:ℂ))
  have h' := component (tuple_hol S.hol F) q v i
  rw [he,mvfderiv_const,zero_apply,hv] at h'
  exact zero_ne_one h'

end System

end KahlerRigidity.UniformDynamics
