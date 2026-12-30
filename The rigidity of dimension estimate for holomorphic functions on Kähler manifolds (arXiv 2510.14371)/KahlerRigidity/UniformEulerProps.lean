import KahlerRigidity.UniformEulerBasic

/-!
# Algebra of truncated derivations

The finite-dimensional part of an ambient operator is its action
on the bounded degree space. Both preservation of the filtration
and the product rule descend under restriction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open PoincareMT Set Metric Filter Real
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.UniformEuler

open CheegerColding Liu Liu.GrowthApproximation UniformDerivation

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}
  {L : Module.End ℂ (X → ℂ)}

theorem mono {e : ℕ} (h : e ≤ d) : growthSpace A p e ≤ growthSpace A p d := by
  rw [← realGrowth_nat, ← realGrowth_nat]
  exact realGrowth_mono A p (Nat.cast_le.mpr h)

theorem maps (h : L ∈ filtered A p d) : ∀ f ∈ growthSpace A p d, L f ∈ growthSpace A p d := by
  rw [← realGrowth_nat]
  exact h d (Nat.cast_nonneg d) le_rfl

theorem Good.mono {e : ℕ} (h : Good A p d L) (he : e ≤ d) : Good A p e L := by
  refine ⟨fun a ha hb => h.1 a ha (hb.trans (Nat.cast_le.mpr he)),?_⟩
  intro f hf g hg hfg
  exact h.2 f (UniformEuler.mono he hf) g (UniformEuler.mono he hg)
    (UniformEuler.mono he hfg)

theorem Good.zero : Good A p d 0 :=
  ⟨(filtered A p d).zero_mem, by intro f _ g _ _; simp⟩

theorem Good.add {T : Module.End ℂ (X → ℂ)}
    (h : Good A p d L) (k : Good A p d T) : Good A p d (L+T) := by
  refine ⟨(filtered A p d).add_mem h.1 k.1,fun f hf g hg hfg => ?_⟩
  simp only [LinearMap.add_apply,h.2 f hf g hg hfg,k.2 f hf g hg hfg,add_mul,mul_add]
  abel

theorem Good.smul (c : ℂ) (h : Good A p d L) : Good A p d (c • L) := by
  refine ⟨(filtered A p d).smul_mem c h.1,fun f hf g hg hfg => ?_⟩
  simp only [LinearMap.smul_apply,h.2 f hf g hg hfg,smul_add,smul_mul_assoc,mul_smul_comm]

/-- Coordinate representation of a filtered operator on the truncation. -/
def act (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    filtered A p d →ₗ[ℂ] Module.End ℂ (growthSpace A p d) where
  toFun L := L.val.restrict (maps L.property)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_apply (T : filtered A p d) (f : growthSpace A p d) :
    (act A p d T f).val = T.val f.val := rfl

/-- Restrictions to d of all product rules through degree d+j. -/
def image (A : Subalgebra ℂ (X → ℂ)) (p : X) (d j : ℕ) :
    Submodule ℂ (Module.End ℂ (growthSpace A p d)) where
  carrier := {M | ∃ T : Module.End ℂ (X → ℂ), Good A p (d+j) T ∧
    ∀ f : growthSpace A p d, T f.val = (M f).val}
  zero_mem' := ⟨0,Good.zero,fun _ => rfl⟩
  add_mem' := by
    rintro M N ⟨T,hT,ht⟩ ⟨U,hU,hu⟩
    refine ⟨T+U,hT.add hU,fun f => ?_⟩
    rw [LinearMap.add_apply,ht f,hu f]; rfl
  smul_mem' := by
    rintro c M ⟨T,hT,ht⟩
    refine ⟨c • T,hT.smul c,fun f => ?_⟩
    rw [LinearMap.smul_apply,ht f]; rfl

theorem image_anti (A : Subalgebra ℂ (X → ℂ)) (p : X) (d : ℕ) :
    Antitone (image A p d) := by
  rintro i j hij M ⟨T,hT,ht⟩
  exact ⟨T,hT.mono (Nat.add_le_add_left hij d),ht⟩

end KahlerRigidity.UniformEuler
