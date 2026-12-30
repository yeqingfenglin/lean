import KahlerRigidity.GrowthExponentSplitting
import KahlerRigidity.GrowthExponentComparison

/-!
# Uniformly bounded projections for the growth splitting

Induction over the finite ordered set of degrees removes the largest
term at each step by comparing two concentric balls. The bound holds
for every tuple of elements of the summands, uniformly in the radius.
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

namespace GrowthSplitting

variable (L : GrowthSplitting A p d) {S : Finset ℝ}

theorem space_le_realGrowth (ha : α ∈ L.degrees) :
    L.space α ≤ realGrowth A p α := by
  rw [L.filtered α (L.nonneg _ ha) (L.bounded _ ha)]
  exact le_iSup_of_le α (le_iSup_of_le ha (le_iSup_of_le le_rfl le_rfl))

theorem sum_mem_realGrowth (hS : S ⊆ L.degrees)
    (ha : ∀ β ∈ S, β ≤ α) (v : ℝ → X → ℂ)
    (hv : ∀ β ∈ S, v β ∈ L.space β) :
    (∑ β ∈ S, v β) ∈ realGrowth A p α := by
  apply Submodule.sum_mem
  intro β hβ
  exact realGrowth_mono A p (ha _ hβ) (L.space_le_realGrowth (hS hβ) (hv _ hβ))

theorem proj_unique {f : growthSpace A p d} {v : ℝ → X → ℂ}
    (hv : ∀ α ∈ L.degrees, v α ∈ L.space α)
    (hs : ∑ α ∈ L.degrees, v α = f.val) (ha : α ∈ L.degrees) :
    L.proj α f = v α := by
  have h := L.independent (fun β => L.proj β f - v β)
    (fun β hβ => (L.space β).sub_mem (L.proj_mem β hβ f) (hv β hβ))
    (by rw [Finset.sum_sub_distrib,L.sum_proj,hs,sub_self]) _ ha
  exact sub_eq_zero.mp h

theorem proj_of_mem (ha : α ∈ L.degrees) (hb : β ∈ L.degrees)
    {f : growthSpace A p d} (hf : f.val ∈ L.space β) :
    L.proj α f = if α = β then f.val else 0 := by
  refine L.proj_unique (v := fun γ => if γ = β then f.val else 0) ?_ ?_ ha
  · intro γ _
    by_cases he : γ = β
    · subst γ
      simpa using hf
    simp [he]
  rw [Finset.sum_ite_eq',if_pos hb]

variable [ProperSpace X]

theorem partial_bound (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g)
    (hS : S ⊆ L.degrees) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ v : ℝ → X → ℂ, (∀ β ∈ S, v β ∈ L.space β) →
      ∀ α ∈ S, maxModulus p (v α) R ≤ C * maxModulus p (∑ β ∈ S, v β) R := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨1,zero_lt_one,Eventually.of_forall (by simp)⟩
  | insert a S ha ih =>
    have h₀ : a ∉ S := fun h => (ha _ h).false
    have ha' : a ∈ L.degrees := hS (Finset.mem_insert_self _ _)
    have hS' : S ⊆ L.degrees := fun _ h => hS (Finset.mem_insert_of_mem h)
    rcases S.eq_empty_or_nonempty with rfl|hn
    · refine ⟨1,zero_lt_one,Eventually.of_forall fun R v _ α hα => ?_⟩
      simp at hα
      simp [hα]
    let b := S.max' hn
    have hb : b ∈ S := S.max'_mem hn
    have hba := ha _ hb
    obtain ⟨t,ht',hsep⟩ := separate_scales hba
    have ht₀ := zero_lt_one.trans ht'
    obtain ⟨C,hC,h⟩ := ih hS'
    refine ⟨max 5 (C*6),by positivity,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ),h,
      (tendsto_id.const_mul_atTop ht₀).eventually (L.uniform a ha' _ (inv_pos.mpr ht₀))]
      with R hR hr hlead
    intro v hv α hα
    have hv' : ∀ β ∈ S, v β ∈ L.space β := fun _ h' => hv _ (Finset.mem_insert_of_mem h')
    have hw := hv _ (Finset.mem_insert_self a S)
    have hf := L.space_le_realGrowth ha' hw
    have hg := L.sum_mem_realGrowth (α := b) hS' (fun _ h' => Finset.le_max' _ _ h') v hv'
    obtain ⟨hu,hl⟩ := compare_leading ht hc (L.nonneg _ (hS' hb)) hba ht' hsep hR
      hf hg (hlead _ hw)
    have hpos := modulus_nonneg p ((hc _ hf.1).add (hc _ hg.1)) hR
    rw [Finset.sum_insert h₀]
    rcases Finset.mem_insert.mp hα with rfl|hα
    · exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    refine (hr v hv' _ hα).trans ((mul_le_mul_of_nonneg_left hl hC.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos

theorem proj_bound (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ f : growthSpace A p d, ∀ α ∈ L.degrees,
        maxModulus p (L.proj α f) R ≤ C * maxModulus p f.val R := by
  obtain ⟨C,hC,h⟩ := L.partial_bound ht hc (Finset.Subset.refl _)
  refine ⟨C,hC,h.mono fun R hR f α hα => ?_⟩
  have hs := hR (fun β => L.proj β f) (fun β hβ => L.proj_mem β hβ f) α hα
  rw [L.sum_proj] at hs
  exact hs

/-- Enlarge the constant to cover all radii at least one. -/
theorem proj_bound_from_one (ht : ThreeCircle p A) (hc : ∀ g ∈ A, Continuous g) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ f : growthSpace A p d, ∀ α ∈ L.degrees,
        maxModulus p (L.proj α f) R ≤ C * maxModulus p f.val R := by
  obtain ⟨C,hC,h⟩ := L.proj_bound ht hc
  obtain ⟨s,hs⟩ := eventually_atTop.mp h
  let r := max s 1
  have hr : 1 ≤ r := le_max_right _ _
  have hr' := zero_lt_one.trans_le hr
  have hsr : s ≤ r := le_max_left _ _
  refine ⟨C*r^d,by positivity,fun R hR f α hα => ?_⟩
  have hR' := zero_lt_one.trans_le hR
  have hf := hc _ f.property.1
  rcases le_total r R with hle|hle
  · exact (hs R (hsr.trans hle) f α hα).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC.le (one_le_pow₀ hr)) (modulus_nonneg p hf hR'))
  have h₀ := modulus_mono p (hc _ (L.le _ hα (L.proj_mem _ hα f)).1) hR' hle
  have h₁ := realGrowth_ratio ht hc (Nat.cast_nonneg d)
    (show f.val ∈ realGrowth A p d by rw [realGrowth_nat]; exact f.property) zero_lt_one hr
  rw [mul_one,rpow_natCast] at h₁
  rw [mul_assoc]
  exact (h₀.trans (hs _ hsr f α hα)).trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left (modulus_mono p hf zero_lt_one hR) (by positivity))) hC.le)

end GrowthSplitting

end KahlerRigidity.Liu.GrowthApproximation
