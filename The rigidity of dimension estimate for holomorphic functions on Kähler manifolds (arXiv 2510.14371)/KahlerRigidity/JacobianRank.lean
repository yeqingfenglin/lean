import KahlerRigidity.JacobianTuple
import Mathlib.Analysis.Matrix.Order

/-!
# The regular locus detected by the real Jacobian
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {n : ℕ} {x : X} (K : ParallelComplexStructure D)
open scoped Matrix.Norms.Operator Matrix
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)
variable {F : X → (Fin n → ℂ)}
open UniformWeight

open private part from KahlerRigidity.UniformWeight

theorem gram_posSemidef (D : LeviCivitaData g) (F : X → E) (x : X) :
    (gram g (frame D F) x).PosSemidef := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  exact Matrix.posSemidef_gram ℝ (fun i => frame D F i x)

theorem jacSq_nonneg (D : LeviCivitaData g) (F : X → E) (x : X) :
    0 ≤ jacSq D F x :=
  (gram_posSemidef D F x).det_nonneg

theorem jacSq_pos_iff (D : LeviCivitaData g) (F : X → E) (x : X) :
    0 < jacSq D F x ↔ LinearIndependent ℝ (fun i => frame D F i x) := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  have h : 0 < jacSq D F x ↔ (gram g (frame D F) x).PosDef :=
    ⟨fun hp => (gram_posSemidef D F x).posDef_iff_det_ne_zero.mpr hp.ne',
      fun hd => hd.det_pos⟩
  exact h.trans (Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ) (v := fun i => frame D F i x))

omit [IsManifold (𝓡 m) ∞ X] in
theorem frame_count (h : m = 2*n) (x : X) :
    Fintype.card Idx = Module.finrank ℝ (TX x) := by
  change Fintype.card Idx = Module.finrank ℝ (EuclideanSpace ℝ (Fin m))
  simp [h,two_mul]

theorem column_zero (hf : HolomorphicTuple K F) (x : X) (v : TX x) :
    column F x v = 0 ↔ ∀ i, g.inner x (frame D F i x) v = 0 := by
  have hr (i : Fin n) : g.inner x (frame D F (Sum.inl i) x) v = (column F x v i).re := by
    rw [frame,D.inner_gradient]
    exact part ((hf i).1 x) Complex.reCLM v
  have hi (i : Fin n) : g.inner x (frame D F (Sum.inr i) x) v = (column F x v i).im := by
    rw [frame,D.inner_gradient]
    exact part ((hf i).1 x) Complex.imCLM v
  constructor
  · rintro h (i|i)
    · rw [hr,h]; rfl
    · rw [hi,h]; rfl
  · intro h
    funext i
    exact Complex.ext ((hr i).symm.trans (h _)) ((hi i).symm.trans (h _))

theorem jacSq_pos_iff_rank (hf : HolomorphicTuple K F) (hdim : m = 2*n) (x : X) :
    0 < jacSq D F x ↔ Nondegenerate m F x := by
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ (TX x) := inferInstanceAs
    (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin m)))
  let f : Idx → TX x := fun i => frame D F i x
  rw [jacSq_pos_iff]
  constructor
  · intro hi v hv hc
    have he := (column_zero K hf x v).mp hc
    let b := basisOfLinearIndependentOfCardEqFinrank' (fun i => frame D F i x) hi (frame_count hdim x)
    have hz : g.inner x v v = 0 := by
      have hh (i : Idx) : g.inner x v (b i) = 0 := by
        rw [g.symm]
        simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank'] using he i
      have hw := congrArg (g.inner x v) (b.sum_repr v)
      simpa only [map_sum,map_smul,smul_eq_mul,hh,mul_zero,Finset.sum_const_zero] using hw.symm
    exact (g.pos x v hv).ne' hz
  · intro hn
    have hspan : Submodule.span ℝ (range f) = ⊤ := by
      apply Submodule.orthogonal_eq_bot_iff.mp
      refine eq_bot_iff.mpr ?_
      intro v hv
      change v = 0
      by_contra he
      apply hn v he
      rw [column_zero K hf]
      intro i
      exact hv _ (Submodule.subset_span (mem_range_self i))
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (frame_count hdim x)

theorem jacSq_plane (hf : HolomorphicTuple K F) (hdim : m = 2*n)
    (h : 0 < jacSq D F x) (v : TX x) :
    K.planeTrace (fun y => Real.log (jacSq D F y)) x v = 4 * D.ricci x v v := by
  let _ : FiniteDimensional ℝ (TX x) := inferInstanceAs
    (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin m)))
  let b := basisOfLinearIndependentOfCardEqFinrank' (fun i => frame D F i x)
    ((jacSq_pos_iff D F x).mp h) (frame_count hdim x)
  exact jacSq_plane_of_basis K hf h b (fun _ => by simp only [b,coe_basisOfLinearIndependentOfCardEqFinrank']) v

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
