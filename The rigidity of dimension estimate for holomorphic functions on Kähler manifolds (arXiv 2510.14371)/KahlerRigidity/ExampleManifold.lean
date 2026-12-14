import KahlerRigidity.ExampleDimension
import KahlerRigidity.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # The complete complex manifold in Proposition 5.1 -/

noncomputable section
namespace KahlerRigidity.ExampleMetric

open scoped Manifold ContDiff

variable (σ : Type*) [Fintype σ] (lam : ℝ) [Fact (0 < lam)] [Fact (lam < 1)]

/-- The weighted complex line times the standard complex coordinate space. -/
abbrev Model := Space lam (EuclideanSpace ℂ σ)

/-- The global chart is a homeomorphism for the proved path metric. -/
def chart : Model σ lam ≃ₜ (Option σ → ℂ) where
  toFun x i := i.elim x.coords.1 (fun j => x.coords.2 j)
  invFun z := ⟨z none, WithLp.toLp 2 (fun i => z (some i))⟩
  left_inv _ := rfl
  right_inv z := funext fun i => by cases i <;> rfl
  continuous_toFun := by
    have h : Continuous (fun x : Model σ lam => x.coords) := continuous_coords
    apply continuous_pi
    intro i
    cases i with
    | none => exact h.fst
    | some i =>
      let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ => ℂ)
      exact (continuous_apply i).comp (L.continuous.comp h.snd)
  continuous_invFun := by
    let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ => ℂ)
    refine continuous_mk.comp ((continuous_apply none).prodMk (L.symm.continuous.comp ?_))
    exact continuous_pi (fun i => continuous_apply (some i))

instance charted : ChartedSpace (Option σ → ℂ) (Model σ lam) :=
  (chart σ lam).toOpenPartialHomeomorph.singletonChartedSpace rfl

instance manifold (k : ℕ∞ω) : IsManifold 𝓘(ℂ, Option σ → ℂ) k (Model σ lam) :=
  (chart σ lam).toOpenPartialHomeomorph.isManifold_singleton rfl

theorem chart_holomorphic :
    MDifferentiable 𝓘(ℂ, Option σ → ℂ) 𝓘(ℂ, Option σ → ℂ) (chart σ lam) := by
  intro x
  exact mdifferentiableAt_atlas (I := 𝓘(ℂ, Option σ → ℂ))
    (e := (chart σ lam).toOpenPartialHomeomorph) (by exact Set.mem_singleton _) (x := x)
    (Set.mem_univ _)

theorem chart_symm_holomorphic :
    MDifferentiable 𝓘(ℂ, Option σ → ℂ) 𝓘(ℂ, Option σ → ℂ) (chart σ lam).symm := by
  intro z
  exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Option σ → ℂ))
    (e := (chart σ lam).toOpenPartialHomeomorph) (by exact Set.mem_singleton _) (x := z)
    (Set.mem_univ _)

/-- This is the full holomorphic algebra in the global complex chart. -/
def sections (d : ℕ) :=
  growthSpace (holAlgebra 𝓘(ℂ, Option σ → ℂ) (Model σ lam)) ((chart σ lam).symm 0) d

theorem fromOrigin_eq (z : Option σ → ℂ) :
    fromOrigin lam z = dist ((chart σ lam).symm 0) ((chart σ lam).symm z) := rfl

/-- Changing between the actual charted manifold and the coordinates used in
the monomial calculation preserves the function space. -/
def sectionsEquiv (d : ℕ) : sections σ lam d ≃ₗ[ℂ] metricEntire σ lam d := by
  let c := chart σ lam
  let F : sections σ lam d →ₗ[ℂ] metricEntire σ lam d :=
    { toFun := fun f => ⟨f.val ∘ c.symm, by
        have hf : MDifferentiable 𝓘(ℂ, Option σ → ℂ) 𝓘(ℂ, ℂ) f.val := f.property.1
        obtain ⟨M,hM,hb⟩ := (mem_growthSpace.mp f.property).2
        exact ⟨mdifferentiable_iff_differentiable.mp (hf.comp (chart_symm_holomorphic σ lam)),
          M,hM,fun z => hb (c.symm z)⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    apply Subtype.ext
    funext x
    obtain ⟨z,rfl⟩ := c.symm.surjective x
    exact congrFun (congrArg Subtype.val h) z
  · intro f
    obtain ⟨hf,M,hM,hb⟩ := f.property
    have hh : f.val ∘ c ∈ sections σ lam d := by
      apply mem_growthSpace.mpr
      refine ⟨(mdifferentiable_iff_differentiable.mpr hf).comp (chart_holomorphic σ lam),
        M,hM,fun x => ?_⟩
      have he := hb (c x)
      rw [fromOrigin_eq] at he
      change ‖f.val (c x)‖ ≤ M * (1 + dist (c.symm 0) (c.symm (c x))) ^ d at he
      rw [c.symm_apply_apply] at he
      exact he
    refine ⟨⟨_,hh⟩,Subtype.ext ?_⟩
    funext z
    exact congrArg f.val (c.apply_symm_apply z)

/-- Proposition 5.1(ii) for a complete metric space with its complex atlas. -/
theorem sections_dimension {d : ℕ} (hd : 1 ≤ d) (hl : ((d : ℝ)-1)/d < lam) :
    Module.finrank ℂ (sections σ lam d) = N₂ (Fintype.card σ + 1) d := by
  rw [(sectionsEquiv σ lam d).finrank_eq, metric_dimension σ hd hl Fact.out]

end KahlerRigidity.ExampleMetric
