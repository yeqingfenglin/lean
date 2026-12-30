import KahlerRigidity.LiuAtlas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Interpolation of first jets in a finite-dimensional space

With a fixed growth degree the range of the jet map is closed even
for an infinite set of evaluation points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)

local notation "C" => 𝓘(ℝ, ℂ)

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem mvfderiv_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → ℂ} {x : X} (hf : ContMDiffAt Iᵣ C ∞ f x)
    (L : ℂ →L[ℝ] E) (v : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ (L ∘ f) x v = L (mvfderiv Iᵣ f x v) := by
  unfold mvfderiv
  rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

omit [IsManifold (𝓡 (m+1)) ∞ X] in
theorem jet_interpolate {S : Set X} {P : Submodule ℂ (X → ℂ)}
    (hf : FiniteDimensional ℂ P) (hs : ∀ f ∈ P, ContMDiff Iᵣ C ∞ f)
    {ψ : X → ℂ} {H : ℝ → X → ℂ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ P)
    (ht : ∀ q ∈ S, Tendsto (fun r => H r q) (𝓝[>] 0) (𝓝 (ψ q)) ∧
      ∀ v, Tendsto (fun r => mvfderiv Iᵣ (H r) q v) (𝓝[>] 0) (𝓝 (mvfderiv Iᵣ ψ q v))) :
    ∃ f ∈ P, ∀ q ∈ S, f q = ψ q ∧ mvfderiv Iᵣ f q = mvfderiv Iᵣ ψ q := by
  let J (f : X → ℂ) (q : S) (v : TangentSpace Iᵣ q.val) :=
    f q.val + mvfderiv Iᵣ f q.val v
  let L : P →ₗ[ℂ] ((q : S) → TangentSpace Iᵣ q.val → ℂ) :=
    { toFun := fun f => J f.val
      map_add' := by
        intro f g
        funext q v
        have h₁ := (hs f f.property q.val).mdifferentiableAt (by simp)
        have h₂ := (hs g g.property q.val).mdifferentiableAt (by simp)
        change (f.val q.val + g.val q.val) + mvfderiv Iᵣ (f.val + g.val) q.val v =
          (f.val q.val + mvfderiv Iᵣ f.val q.val v) + (g.val q.val + mvfderiv Iᵣ g.val q.val v)
        rw [mvfderiv_add h₁ h₂,add_apply]
        abel
      map_smul' := by
        intro a f
        funext q v
        let T : ℂ →L[ℝ] ℂ := a • ContinuousLinearMap.id ℝ ℂ
        change a • f.val q.val + mvfderiv Iᵣ (T ∘ f.val) q.val v = a • J f.val q v
        rw [mvfderiv_linear (hs f f.property q.val)]
        dsimp only [J]
        rw [smul_add]
        rfl }
  have hlim : Tendsto (fun r => J (H r)) (𝓝[>] 0) (𝓝 (J ψ)) :=
    tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun v =>
      (ht q q.property).1.add ((ht q q.property).2 v)
  have hr : J ψ ∈ L.range := L.range.closed_of_finiteDimensional.mem_of_tendsto hlim
    (hh.mono fun r hr => ⟨⟨H r,hr⟩,rfl⟩)
  obtain ⟨f,hf⟩ := hr
  refine ⟨f,f.property,fun q hq => ?_⟩
  have he (v : TangentSpace Iᵣ q) : f.val q + mvfderiv Iᵣ f.val q v =
      ψ q + mvfderiv Iᵣ ψ q v := congrFun (congrFun hf ⟨q,hq⟩) v
  have h₀ : f.val q = ψ q := by simpa using he 0
  refine ⟨h₀,ContinuousLinearMap.ext fun v => ?_⟩
  exact add_left_cancel (by simpa only [h₀] using he v :
    ψ q + mvfderiv Iᵣ f.val q v = ψ q + mvfderiv Iᵣ ψ q v)

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
