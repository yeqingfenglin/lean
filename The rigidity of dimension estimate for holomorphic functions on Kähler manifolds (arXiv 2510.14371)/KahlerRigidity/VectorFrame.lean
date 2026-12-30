import KahlerRigidity.VectorBochnerRegularity
import KahlerRigidity.UniformWeightAdjoint

/-!
# Local smooth orthonormal frames

Starting with a prescribed orthonormal basis at the center, extend its
vectors one at a time. All denominators are positive on a neighborhood
of the center. No smooth choice of the pointwise metric bases is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : TM} {θ : X → ℝ} {x : X}


theorem smoothField_sum {ι : Type*} (s : Finset ι) {V : ι → TM}
    (h : ∀ i ∈ s, SmoothField (V i) x) :
    SmoothField (fun y => ∑ i ∈ s, V i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Eventually.of_forall (fun _ => Bundle.contMDiffAt_zeroSection _ _)
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [h a (Finset.mem_insert_self _ _),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))] with y hy hz
    exact hy.add_section hz

def OrthoAt (g : RiemannianMetric m X) (U : Fin m → TM) (s : Finset (Fin m))
    (y : X) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, g.inner y (U i y) (U j y) = if i = j then 1 else 0

theorem orthogonal_remainder {s : Finset (Fin m)} {U : Fin m → TM}
    (hs : ∀ i ∈ s, SmoothField (U i) x)
    (ho : ∀ᶠ y in 𝓝 x, OrthoAt g U s y)
    {v : TX x} (hv : g.inner x v v = 1)
    (he : ∀ i ∈ s, g.inner x (U i x) v = 0) :
    ∃ W : TM, SmoothField W x ∧ W x = v ∧
      ∀ᶠ y in 𝓝 x, g.inner y (W y) (W y) = 1 ∧
        ∀ i ∈ s, g.inner y (U i y) (W y) = 0 := by
  let V := FiberBundle.extend H v
  let P := fun i y => g.inner y (U i y) (V y) • U i y
  let A := fun y => V y - ∑ i ∈ s, P i y
  have hV : SmoothField V x := extend_reg v
  have hP : ∀ i ∈ s, SmoothField (P i) x := by
    intro i hi
    filter_upwards [hs i hi,inner_reg g (hs i hi) hV] with y h₁ h₂
    exact h₂.smul_section h₁
  have hA : SmoothField A x := by
    filter_upwards [hV,smoothField_sum s hP] with y hy hz
    exact hy.sub_section hz
  have hx : A x = v := by
    unfold A
    rw [Finset.sum_eq_zero (s := s) (f := fun i => P i x)
      (fun i hi => by simp [P,V,he i hi])]
    simp [V]
  have hn : g.inner x (A x) (A x) = 1 := by rw [hx,hv]
  have hunit : ∃ a : X → ℝ, SmoothField (fun y => a y • A y) x ∧ a x = 1 ∧
      ∀ᶠ y in 𝓝 x, g.inner y (a y • A y) (a y • A y) = 1 := by
    let f := fun y => g.inner y (A y) (A y)
    have hf := inner_reg g hA hA
    have hp : ∀ᶠ y in 𝓝 x, 0 < f y :=
      hf.self_of_nhds.continuousAt.eventually (Ioi_mem_nhds (show 0 < f x by simp [f,hn]))
    let a := fun y => (Real.sqrt (f y))⁻¹
    refine ⟨a, ?_, by simp [a,f,hn],?_⟩
    · filter_upwards [hA,hf,hp] with y hy hs hy'
      exact (((Real.contDiffAt_sqrt hy'.ne').contMDiffAt.comp y hs).inv₀
        (Real.sqrt_pos.mpr hy').ne').smul_section hy
    · filter_upwards [hp] with y hy
      simp only [map_smul, smul_apply, smul_eq_mul]
      change (Real.sqrt (f y))⁻¹ * ((Real.sqrt (f y))⁻¹ * f y) = 1
      rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt hy.le,inv_mul_cancel₀ hy.ne']
  obtain ⟨a,hW,hx',hn'⟩ := hunit
  refine ⟨_,hW,by rw [hx',one_smul,hx],?_⟩
  filter_upwards [ho,hn'] with y hy hy'
  refine ⟨hy',fun i hi => ?_⟩
  have hz : g.inner y (U i y) (A y) = 0 := by
    simp only [A,P,map_sub,map_sum,map_smul,smul_eq_mul]
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun t => g.inner y (U j y) (V y) * t)
      (hy i hi j hj))]
    simp [mul_ite,hi]
  rw [map_smul,hz,smul_zero]

theorem partial_frame (v : Fin m → TX x)
    (hv : ∀ i j, g.inner x (v i) (v j) = if i = j then 1 else 0)
    (s : Finset (Fin m)) :
    ∃ U : Fin m → TM, (∀ i ∈ s, SmoothField (U i) x ∧ U i x = v i) ∧
      ∀ᶠ y in 𝓝 x, OrthoAt g U s y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,Eventually.of_forall fun y => by simp [OrthoAt]⟩
  | @insert a s ha ih =>
    obtain ⟨U,hU,ho⟩ := ih
    have hn : g.inner x (v a) (v a) = 1 := by simp [hv]
    have hh : ∀ i ∈ s, g.inner x (U i x) (v a) = 0 := by
      intro i hi
      rw [(hU i hi).2,hv,if_neg (show i ≠ a by rintro rfl; contradiction)]
    obtain ⟨W,hW,hx,hne⟩ := orthogonal_remainder (fun i hi => (hU i hi).1) ho hn hh
    refine ⟨fun i => if i = a then W else U i,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · simpa using And.intro hW hx
      simpa [show i ≠ a by rintro rfl; contradiction] using hU i hi
    filter_upwards [ho,hne] with y hy hny
    have hne' : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
    intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl|hi' <;>
      rcases Finset.mem_insert.mp hj with rfl|hj
    · simp [hny.1]
    · simp only [if_true,if_neg (hne' j hj),if_neg (hne' j hj).symm]
      rw [g.symm,hny.2 j hj]
    · simp [hne' i hi',hny.2 i hi']
    · simp [hne' i hi',hne' j hj,hy i hi' j hj]

theorem local_frame (g : RiemannianMetric m X) (x : X) :
    ∃ U : Fin m → TM, ∀ᶠ y in 𝓝 x,
      OrthoAt g U Finset.univ y ∧ ∀ i, ContMDiffAt Iᵣ IT ∞ (T% (U i)) y := by
  let : Bundle.RiemannianBundle (TX : X → Type _) := ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (TX x) = m := by
    change Module.finrank ℝ H = m
    simp
  let b := (g.orthonormalBasis x).reindex (finCongr hdim)
  obtain ⟨U,hU,ho⟩ := partial_frame (g := g) (x := x) b b.inner_eq_ite Finset.univ
  refine ⟨U,ho.and (eventually_all.mpr fun i => (hU i (Finset.mem_univ _)).1)⟩

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
