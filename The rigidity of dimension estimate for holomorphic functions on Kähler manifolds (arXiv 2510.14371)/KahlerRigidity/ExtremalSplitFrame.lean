import KahlerRigidity.ExtremalSplitRadial
import KahlerRigidity.ExtremalSplitBianchi

/-!
# A local radial frame and the image of a parallel tensor

Parallel transport along the radial lines preserves every contraction of
the given parallel tensor. The resulting covectors are exactly those for
which we will construct global parallel extensions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y


open Bundle Manifold
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {p x : X} {r : ℝ} {k : ℕ}

structure RadialFrame (D : LeviCivitaData g) (p : X) where
  r : ℝ
  pos : 0 < r
  dom : Metric.ball (0 : E) r ⊆ centeredChartDomain p
  field : TX p → ((y : X) → TX y)
  center : ∀ v, field v p = v
  smooth : ∀ v y, y ∈ radialNeighborhood (n := m) p r → SmoothField (field v) y
  along : ∀ v y, y ∈ radialNeighborhood (n := m) p r →
    D.connection (field v) y (radial p y) = 0
  onto : ∀ y, y ∈ radialNeighborhood (n := m) p r →
    ∀ w : TX y, ∃ v : TX p, field v y = w

theorem radial_frame (D : LeviCivitaData g) (p : X) : Nonempty (RadialFrame D p) := by
  let : Bundle.RiemannianBundle (TangentSpace IR : X → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r,Y,hr,hrU,hY,hYp,hpar,_,_,P,hP⟩ := D.exists_radialParallelIsometries_with_jets p
  refine ⟨⟨r,hr,hrU,fun v => fieldFromCenteredCoordinates p (Y v),hYp,?_,?_,?_⟩⟩
  · intro v y hy
    filter_upwards [extChartAt_source_mem_nhds' hy.1] with z hz
    exact contMDiffAt_fieldFromCenteredCoordinates p (hY v).contDiffAt hz
  · intro v y hy
    let e := trivializationAt E (TangentSpace IR) p
    let u := extChartAt IR p y - extChartAt IR p p
    have hu : u ∈ Metric.ball 0 r := hy.2
    have hd := (hY v).differentiable (by simp) u
    have hu' : HasDerivAt (fun t : ℝ => t • u) u 1 := by
      simpa only [one_smul] using! (hasDerivAt_id' (1:ℝ)).smul_const u
    have hdf : HasFDerivAt (Y v) (fderiv ℝ (Y v) u) ((1:ℝ) • u) := by
      rw [one_smul]
      exact hd.hasFDerivAt
    have hdt := (hdf.comp_hasDerivAt 1 hu').unique (hpar v u hu 1 ⟨by norm_num,le_rfl⟩)
    rw [one_smul] at hdt
    have h₁ := D.coordinate_connection_fieldFromCenteredCoordinates p (hY v).contDiffAt
      hy.1 (radial p y)
    have h₂ : e.continuousLinearMapAt ℝ y (radial p y) = u :=
      coordinateRepresentative_fieldFromCenteredCoordinates p id hy.1
    rw [h₂] at h₁
    have h₃ : e.continuousLinearMapAt ℝ y
        (D.connection (fieldFromCenteredCoordinates p (Y v)) y (radial p y)) = 0 :=
      h₁.trans (eq_neg_iff_add_eq_zero.mp hdt)
    have h₄ := congrArg (e.symmL ℝ y) h₃
    rwa [e.symmL_continuousLinearMapAt (mem_tangentTrivialization_of_mem_extChartAt hy.1),
      map_zero] at h₄
  · intro y hy w
    obtain ⟨v,hv⟩ := (P ⟨y,hy⟩).surjective w
    exact ⟨v,(hP ⟨y,hy⟩ v).symm.trans hv⟩

def Admissible (T : CovariantTensorEvaluation m X (k+1)) (x : X) (v : TX x) : Prop :=
  ∃ z : Fin k → TX x, ∀ w : TX x, g.inner x v w = T x (Fin.cons w z)

variable {T : CovariantTensorEvaluation m X (k+1)}

theorem admissible_flat (P : Potential D) (hc : P.Coercive)
    (hT : IsSmoothCovariantTensor T) (hs : P.Supported T)
    (hp : D.covariantTensorDerivative T = 0)
    {v : TX x} (hv : Admissible (g := g) T x v) (a b : TX x) :
    D.curvature x a b v = 0 := by
  obtain ⟨z,hz⟩ := hv
  apply (g.inner_isInvertible x).injective
  ext w
  rw [map_zero,zero_apply]
  change D.curvatureTensor x a b w v = 0
  rw [D.curvatureTensor_swap_last]
  unfold curvatureTensor
  rw [g.symm,hz,P.flat_slot hc hT hs hp,neg_zero]

namespace RadialFrame

variable (F : RadialFrame D p)

def U := radialNeighborhood (n := m) p F.r

theorem isOpen : IsOpen F.U := isOpen_radialNeighborhood p F.r

theorem mem : p ∈ F.U := mem_radialNeighborhood p F.pos

theorem metric (hx : x ∈ F.U) (v w : TX p) :
    g.inner x (F.field v x) (F.field w x) = g.inner p v w := by
  let q := fun y => g.inner y (F.field v y) (F.field w y)
  have he (y : X) (hy : y ∈ F.U) : mvfderiv IR q y (radial p y) = -((0:ℕ):ℝ) * q y := by
    unfold q
    rw [inner_derivative D (F.smooth v y hy) (F.smooth w y hy),F.along _ y hy,F.along _ y hy]
    simp
  have hq (y : X) (hy : y ∈ F.U) : ContMDiffAt IR R ∞ q y :=
    Filter.Eventually.self_of_nhds (inner_reg g (F.smooth v y hy) (F.smooth w y hy))
  have h := radial_scalar 0 F.dom hq he hx
  simp only [q,pow_zero,one_mul,F.center] at h
  exact h

theorem tensor (hx : x ∈ F.U)
    (hT : IsSmoothCovariantTensor T) (hp : D.covariantTensorDerivative T = 0)
    (v : Fin (k+1) → TX p) :
    T x (fun i => F.field (v i) x) = T p v := by
  let q := fun y => T y (fun i => F.field (v i) y)
  have hq (y : X) (hy : y ∈ F.U) : ContMDiffAt IR R ∞ q y :=
    hT.contMDiffAt_apply (X := fun i => F.field (v i))
      (fun i => (F.smooth _ y hy).self_of_nhds)
  have he (y : X) (hy : y ∈ F.U) : mvfderiv IR q y (radial p y) = -((0:ℕ):ℝ) * q y := by
    have hd := D.covariantTensorDerivative_on_fields hT (fun i => F.field (v i)) y
      (fun i => (F.smooth _ y hy).self_of_nhds.mdifferentiableAt (by simp)) (radial p y)
    obtain ⟨A,hA⟩ := hT.1 y
    simp only [hp,Pi.zero_apply,F.along _ y hy,hA,A.map_update_zero,
      Finset.sum_const_zero,sub_zero] at hd
    rw [Nat.cast_zero,neg_zero,zero_mul]
    exact hd.symm
  have h := radial_scalar 0 F.dom hq he hx
  simp only [q,pow_zero,one_mul,F.center] at h
  exact h

theorem admissible (hx : x ∈ F.U)
    (hT : IsSmoothCovariantTensor T) (hp : D.covariantTensorDerivative T = 0)
    (v : TX p) :
    Admissible (g := g) T x (F.field v x) ↔ Admissible (g := g) T p v := by
  have he (w : TX p) (z : Fin k → TX p) :
      T x (Fin.cons (F.field w x) (fun i => F.field (z i) x)) =
      T p (Fin.cons w z) := by
    rw [←F.tensor hx hT hp]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  constructor
  · rintro ⟨z,hz⟩
    choose u hu using fun i => F.onto x hx (z i)
    refine ⟨u,fun w => ?_⟩
    rw [←F.metric hx,hz,←he]
    simp only [hu]
  · rintro ⟨z,hz⟩
    refine ⟨fun i => F.field (z i) x,fun w => ?_⟩
    obtain ⟨u,rfl⟩ := F.onto x hx w
    rw [F.metric hx,hz,he]

end RadialFrame

end KahlerRigidity.ExtremalSplit
