import KahlerRigidity.VectorFrame

/-!
# Coordinates in a measurable orthonormal frame

A countable choice of local smooth frames realizes the space of square
integrable sections in one fixed real Hilbert space. The smoothness
statements below concern the local frames before selection.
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

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


def coords (g : RiemannianMetric m X) (U : Fin m → TM) (x : X) (v : TX x) : H :=
  WithLp.toLp 2 (fun i => g.inner x (U i x) v)

def assemble (U : Fin m → TM) (x : X) (w : H) : TX x :=
  ∑ i, w i • U i x

variable {U : Fin m → ∀ x : X, TangentSpace (𝓡 m) x}

theorem assemble_coords (h : OrthoAt g U Finset.univ x) (v : TX x) :
    assemble U x (coords g U x v) = v := by
  let : Bundle.RiemannianBundle (TX : X → Type _) := ⟨g.toRiemannianMetric⟩
  have ho : Orthonormal ℝ (fun i => U i x) :=
    orthonormal_iff_ite.mpr fun i j => h i (Finset.mem_univ _) j (Finset.mem_univ _)
  have hf : Fintype.card (Fin m) = Module.finrank ℝ (TX x) := by
    change Fintype.card (Fin m) = Module.finrank ℝ H
    simp
  let : FiniteDimensional ℝ (TX x) := by
    change FiniteDimensional ℝ H
    infer_instance
  let b := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' hf).ge
  have hs := b.sum_repr v
  simp only [OrthonormalBasis.repr_apply_apply,b,OrthonormalBasis.coe_mk] at hs
  exact hs

theorem coords_assemble (h : OrthoAt g U Finset.univ x) (w : H) :
    coords g U x (assemble U x w) = w := by
  ext i
  change g.inner x (U i x) (∑ j, w j • U j x) = w i
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun t => w j * t)
    (h i (Finset.mem_univ _) j hj))]
  simp [mul_ite]

theorem coords_inner (h : OrthoAt g U Finset.univ x) (v w : TX x) :
    ⟪coords g U x v,coords g U x w⟫_ℝ = g.inner x v w := by
  conv_rhs => lhs; rw [← assemble_coords h v]
  rw [PiLp.inner_apply]
  simp only [assemble,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,
    Real.inner_apply]
  rfl

theorem coords_norm (h : OrthoAt g U Finset.univ x) (v : TX x) :
    ‖coords g U x v‖^2 = g.inner x v v := by
  rw [← real_inner_self_eq_norm_sq,coords_inner h]

theorem coords_add (g : RiemannianMetric m X) (U : Fin m → TM) (x : X) (v w : TX x) :
    coords g U x (v+w) = coords g U x v + coords g U x w := by
  ext i
  exact map_add _ v w

theorem coords_smul (g : RiemannianMetric m X) (U : Fin m → TM) (x : X) (t : ℝ) (v : TX x) :
    coords g U x (t • v) = t • coords g U x v := by
  ext i
  exact map_smul _ t v

theorem coords_sub (g : RiemannianMetric m X) (U : Fin m → TM) (x : X) (v w : TX x) :
    coords g U x (v-w) = coords g U x v - coords g U x w := by
  ext i
  exact map_sub _ v w

@[simp] theorem coords_zero (g : RiemannianMetric m X) (U : Fin m → TM) (x : X) :
    coords g U x 0 = 0 := by
  ext i
  exact map_zero (g.inner x (U i x))

theorem coords_continuous (g : RiemannianMetric m X) {Ω : Set X} (ho : IsOpen Ω)
    (hU : ∀ x ∈ Ω, ∀ i, ContMDiffAt Iᵣ IT ∞ (T% (U i)) x)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) :
    ContinuousOn (fun x => coords g U x (V x)) Ω := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).continuousAt.comp
    (f := fun y i => g.inner y (U i y) (V y)) ?_
  refine continuousAt_pi.mpr fun i => ?_
  have hs : SmoothField (U i) x := (ho.eventually_mem hx).mono fun y hy => hU y hy i
  exact (inner_reg g hs (Eventually.of_forall hV)).self_of_nhds.continuousAt

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
