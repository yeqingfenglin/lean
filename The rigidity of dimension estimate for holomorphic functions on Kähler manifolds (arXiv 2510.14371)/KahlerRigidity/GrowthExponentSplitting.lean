import KahlerRigidity.GrowthExponentDecomposition
import KahlerRigidity.GrowthExponentUniform

/-!
# The growth splitting with simultaneous annular estimates
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter Real
open scoped Topology

namespace KahlerRigidity.Liu.GrowthApproximation
open KahlerRigidity.CheegerColding

variable {X : Type*} [MetricSpace X]
  {A : Subalgebra ℂ (X → ℂ)} {p : X} {f : X → ℂ} {d : ℕ} {α β : ℝ}

variable {S : Finset ℝ}

theorem layer_le_growthSpace (ha : α ∈ growthSpectrum A p d) :
    growthLayer A p α ≤ growthSpace A p d := by
  rw [← realGrowth_nat]
  exact (growthLayer_le A p α).trans (realGrowth_mono A p (growthSpectrum.range ha).2)

variable [ProperSpace X]

theorem layer_projections [FiniteDimensional ℂ (growthSpace A p d)]
    (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (hS : ∀ α, α ∈ S ↔ α ∈ growthSpectrum A p d) :
    ∃ P : ℝ → growthSpace A p d →ₗ[ℂ] (X → ℂ),
      (∀ α, ∀ f, P α f ∈ growthLayer A p α) ∧
      ∀ f, ∑ α ∈ S, P α f = (f : X → ℂ) := by
  let L : ((α : ℝ) → growthLayer A p α) →ₗ[ℂ] growthSpace A p d :=
    { toFun := fun v => ⟨∑ α ∈ S, (v α).val,Submodule.sum_mem _ (fun α hα =>
        layer_le_growthSpace ((hS α).mp hα) (v α).property)⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        apply Subtype.ext
        simp [Finset.smul_sum] }
  have hl : Function.Surjective L := by
    intro f
    obtain ⟨v,hv,_,hs⟩ := growthLayer_decompose ht hc hS f.property
    exact ⟨fun α => ⟨_,hv α⟩,Subtype.ext hs⟩
  obtain ⟨P,hP⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hl)
  refine ⟨fun α => (growthLayer A p α).subtype.comp
    ((LinearMap.proj α).comp P),fun α f => (P f α).property,fun f => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hP f)

/-- The finite growth space has an adapted splitting with simultaneous
scaling estimates on every component. -/
theorem growth_splitting (hg : UniformGradient A) (ht : ∀ x, ThreeCircle x A)
    (hc : ∀ g ∈ A, Continuous g) (p : X) (d : ℕ) :
    Nonempty (GrowthSplitting A p d) := by
  let _ := finite_growth hg ht hc p d
  let S := (finite_growthSpectrum (d := d) (ht p) hc).toFinset
  have hS (α : ℝ) : α ∈ S ↔ α ∈ growthSpectrum A p d := Set.Finite.mem_toFinset _
  have ha (α : ℝ) (hα : α ∈ S) := (growthSpectrum.range ((hS α).mp hα)).1
  have hd (α : ℝ) (hα : α ∈ S) := (growthSpectrum.range ((hS α).mp hα)).2
  obtain ⟨P,hP,hP'⟩ := layer_projections (ht p) hc hS
  refine ⟨{
    degrees := S
    space := growthLayer A p
    proj := P
    proj_mem := fun α _ => hP α
    sum_proj := hP'
    le := fun α hα => layer_le_growthSpace ((hS α).mp hα)
    nonneg := ha
    bounded := hd
    spectrum := hS
    zero_mem := (hS 0).mpr (zero_mem_growthSpectrum A p d)
    zero_space := growthLayer_zero hg p
    degree := fun α hα _ hf hn => growthLayer_degree (ht p) hc (ha _ hα) hf hn
    filtered := fun _ h₀ h₁ => growthLayer_filtered (ht p) hc hS h₀ h₁
    independent := growthLayer_independent ha
    uniform := ?_ }⟩
  intro α hα t ht'
  exact uniform_growth_ratio hg (ht p) hc (growthLayer_le A p α)
    (fun _ hf hn => growthLayer_degree (ht p) hc (ha _ hα) hf hn)
    (ha _ hα) (hd _ hα) ht' (by norm_num)

end KahlerRigidity.Liu.GrowthApproximation
