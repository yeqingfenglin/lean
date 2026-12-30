import KahlerRigidity.FiniteFibersTraceBounds

/-!
# Holomorphicity of the sheet product

A finite chart family at one fiber still enumerates all nearby fibers.
Membership of the selected sheets is locally constant, so the product
is an ordinary product of finitely many holomorphic functions there.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open TopologicalSpace MvPolynomial
open Set Filter MeasureTheory Metric PoincareMT
open scoped ContDiff Topology Manifold Bundle

namespace KahlerRigidity

namespace CheegerColding.GrowthFieldGenerators

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  {p : X} (B : GrowthFieldGenerators n d p)
local notation "E" => (Fin n → ℂ)



open scoped Classical
local notation "Y" => (Fin B.k → ℂ)
local notation "Z" => ((Fin n ⊕ Fin B.k) → ℂ)
local notation "Pₙ" => MvPolynomial (Fin n) ℂ


theorem basePart_differentiable : Differentiable ℂ B.basePart :=
  differentiable_pi.mpr fun i => differentiable_apply (Sum.inl i)

theorem extraPart_differentiable : Differentiable ℂ B.extraPart :=
  differentiable_pi.mpr fun i => differentiable_apply (Sum.inr i)

theorem basePoly_differentiable (P : Pₙ) :
    Differentiable ℂ (fun u : Z => eval (B.basePart u) P) :=
  ((AnalyticOnNhd.eval_mvPolynomial P).contDiff (n := 1) |>.differentiable one_ne_zero).comp
    B.basePart_differentiable

theorem local_traceFactor (T : Set B.affine) (L : Y →L[ℂ] ℂ) (s : E → B.affine)
    (u : Z) (hs : DifferentiableAt ℂ (fun y => (s y).val.2) (B.basePart u))
    (ht : ∀ᶠ y in 𝓝 (B.basePart u), s y ∈ T ↔ s (B.basePart u) ∈ T) :
    DifferentiableAt ℂ (fun w => B.traceFactor T L w (s (B.basePart w))) u := by
  have he := (B.basePart_differentiable u).continuousAt.eventually ht
  by_cases h : s (B.basePart u) ∈ T
  · have hd := L.differentiableAt.comp u ((B.basePoly_differentiable B.scaleDenom u).smul
      ((B.extraPart_differentiable u).sub (hs.comp u (B.basePart_differentiable u))))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [he] with w hw
    rw [traceFactor,if_pos (hw.mpr h)]
    rfl
  · refine (differentiableAt_const (c := (1:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [he] with w hw
    rw [traceFactor,if_neg (mt hw.mp h)]

theorem local_traceProduct (T : Set B.affine) (L : Y →L[ℂ] ℂ) (u : Z)
    (hc : ∀ᶠ z in 𝓝 (B.basePart u), (B.affineProjection ⁻¹' {z}).Finite ∧
      (B.affineProjection ⁻¹' {z}).ncard = B.k)
    (hs : ∀ a : B.affine, B.affineProjection a = B.basePart u →
      ∃ s : E → B.affine, s (B.basePart u) = a ∧ ContinuousAt s (B.basePart u) ∧
        DifferentiableAt ℂ (fun y => (s y).val.2) (B.basePart u) ∧
        (∀ᶠ y in 𝓝 (B.basePart u), B.affineProjection (s y) = y ∧ (s y ∈ T ↔ a ∈ T))) :
    DifferentiableAt ℂ (B.traceProduct T L) u := by
  let z := B.basePart u
  let I := ↥(B.affineFiber z)
  have hcard (w) (h : (B.affineProjection ⁻¹' {w}).Finite ∧
      (B.affineProjection ⁻¹' {w}).ncard = B.k) : (B.affineFiber w).card = B.k := by
    rw [affineFiber,dif_pos h.1,← Set.ncard_eq_toFinset_card _ h.1,h.2]
  choose s hs₀ hs₁ hs₂ hs₃ using fun i : I =>
    hs i ((B.mem_affineFiber hc.self_of_nhds.1 _).mp i.property)
  have hi (i : I) : s i z = i.val := hs₀ i
  have hinj : ∀ᶠ y in 𝓝 z, Function.Injective (fun i => s i y) := by
    change ∀ᶠ y in 𝓝 z, ∀ ⦃i j : I⦄, s i y = s j y → i = j
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have ne : s i z ≠ s j z := by rw [hi,hi]; exact mt Subtype.ext h
    have ht := (hs₁ i).prodMk_nhds (hs₁ j)
    filter_upwards [ht.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds ne)]
      with y hy
    exact fun he => (hy he).elim
  have henum : ∀ᶠ w in 𝓝 z, B.affineFiber w = Finset.univ.image (fun i => s i w) := by
    filter_upwards [hinj,eventually_all.mpr hs₃,hc] with w hw hsw hcw
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact (B.mem_affineFiber hcw.1 _).mpr (hsw i).1
    · rw [Finset.card_image_of_injective _ hw,Finset.card_univ,hcard _ hcw,
        show Fintype.card I = _ from Fintype.card_coe (B.affineFiber z),hcard _ hc.self_of_nhds]
  have hlocal (i : I) :
      DifferentiableAt ℂ (fun w => B.traceFactor T L w (s i (B.basePart w))) u := by
    apply B.local_traceFactor T L (s i) u (hs₂ i)
    filter_upwards [hs₃ i] with w hw
    rw [hs₀ i]
    exact hw.2
  have hd (S : Finset I) :
      DifferentiableAt ℂ (fun w => ∏ i ∈ S, B.traceFactor T L w (s i (B.basePart w))) u := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiableAt_const _
    | @insert i t ht ih =>
      simp_rw [Finset.prod_insert ht]
      exact (hlocal i).mul ih
  refine (hd Finset.univ).congr_of_eventuallyEq ?_
  filter_upwards [(B.basePart_differentiable u).continuousAt.eventually (henum.and hinj)]
    with w hw
  rw [traceProduct,hw.1,Finset.prod_image hw.2.injOn]

end CheegerColding.GrowthFieldGenerators

end KahlerRigidity
