import KahlerRigidity.ContactCovariant

/-! # Sequential compactness for moving unit tangent vectors

After taking a subsequence, all quadratic evaluations with continuous
coefficients in local frames converge on the same unit tangent vector.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

open Bundle Manifold

/-- Regularity tested on local fields suffices. -/
def PairRegular (Q : (y : X) → TX y →ₗ[ℝ] TX y →ₗ[ℝ] ℝ) (x : X) : Prop :=
  ∀ V W : TM, SmoothField V x → SmoothField W x →
    ContinuousAt (fun y => Q y (V y) (W y)) x

def metricPair (g : RiemannianMetric n X) (x : X) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => g.inner x a b)
    (fun a b c => by simp only [map_add, add_apply])
    (fun t a b => by simp only [map_smul, smul_apply])
    (fun a b c => by simp only [map_add])
    (fun t a b => by simp only [map_smul])

theorem metricPair_reg (g : RiemannianMetric n X) (x : X) : PairRegular (metricPair g) x :=
  fun _ _ hV hW => (Filter.Eventually.self_of_nhds (inner_reg g hV hW)).continuousAt

def radialPair (U : TM) (x : X) : TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => D.curvatureTensor x (U x) (K.J x (U x)) a (K.J x b))
    (fun a b c => by rw [D.curvatureTensor_add_third])
    (fun t a b => by rw [D.curvatureTensor_smul_third, smul_eq_mul])
    (fun a b c => by rw [map_add,D.curvatureTensor_add_last])
    (fun t a b => by rw [map_smul,D.curvatureTensor_smul_last,smul_eq_mul])

theorem radialPair_reg {x : X} {U : TM} (hU : SmoothField U x) :
    PairRegular (K.radialPair U) x :=
  fun _ _ hV hW => (Filter.Eventually.self_of_nhds
    (curvature_reg D hU (K.rotate_reg hU) hV (K.rotate_reg hW))).continuousAt

private theorem field_expansion_limit {x : X} {y : ℕ → X}
    (hy : Tendsto y atTop (𝓝 x)) {w : (i : ℕ) → TX (y i)} {v : TX x}
    {ι : Type*} [Fintype ι] (E : ι → ((z : X) → TX z)) (hE : ∀ j, SmoothField (E j) x)
    {c : ℕ → ι → ℝ} {d : ι → ℝ} (hc : ∀ j, Tendsto (fun i => c i j) atTop (𝓝 (d j)))
    (hw : ∀ᶠ i in atTop, w i = ∑ j, c i j • E j (y i)) (hv : v = ∑ j, d j • E j x)
    (Q : (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ) (hQ : PairRegular Q x) :
    Tendsto (fun i => Q (y i) (w i) (w i)) atTop (𝓝 (Q x v v)) := by
  have he (z : X) (a : ι → ℝ) :
      Q z (∑ j, a j • E j z) (∑ k, a k • E k z) =
        ∑ j, ∑ k, a j * (a k * Q z (E j z) (E k z)) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hv, he]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => (hc j).mul ((hc k).mul
      ((hQ _ _ (hE j) (hE k)).tendsto.comp hy)))
  filter_upwards [hw] with i hi
  rw [hi, he]
  rfl

/-- A single extraction works for the metric as well as curvature. -/
theorem unit_vector_subseq (g : RiemannianMetric n X)
    {x : X} {y : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    (w : (i : ℕ) → TX (y i)) (hw : ∀ i, g.inner (y i) (w i) (w i) = 1) :
    ∃ (v : TX x) (φ : ℕ → ℕ), g.inner x v v = 1 ∧ StrictMono φ ∧
      ∀ Q : (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ, PairRegular Q x →
        Tendsto (fun i => Q (y (φ i)) (w (φ i)) (w (φ i))) atTop (𝓝 (Q x v v)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : X → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : FiniteDimensional ℝ (TX x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : X → Type _) x
  let b := g.orthonormalBasis x
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let L (z : X) : TX z →L[ℝ] TX x := (e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z)
  let R (z : X) : TX x →L[ℝ] TX z := (e.symmL ℝ z) ∘L (e.continuousLinearMapAt ℝ x)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hL : ∀ᶠ z in 𝓝 x, ‖L z‖ < 2 :=
    eventually_norm_symmL_trivializationAt_self_comp_lt (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : X → Type _) x one_lt_two
  let u := fun i => L (y i) (w i)
  have hbd : ∀ᶠ i in atTop, u i ∈ Metric.closedBall (0 : TX x) 2 := by
    filter_upwards [hy.eventually hL] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    have hwi : ‖w i‖ = 1 := by
      change Real.sqrt (g.inner (y i) (w i) (w i)) = 1
      rw [hw, Real.sqrt_one]
    exact ((L (y i)).le_opNorm _).trans (by rw [hwi,mul_one]; exact hi.le)
  obtain ⟨v,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq' hbd.frequently
  let ι := Fin (Module.finrank ℝ (TX x))
  let E : ι → ((z : X) → TX z) :=
    fun j => FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (b j)
  have hE (j : ι) : SmoothField (E j) x := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with z hz
    exact (LeviCivitaData.contMDiffOn_extend_baseSet x (b j)).contMDiffAt
      (e.open_baseSet.mem_nhds hz)
  have hyt := hy.comp hφ.tendsto_atTop
  have he : ∀ᶠ i in atTop, w (φ i) =
      ∑ j, b.repr (u (φ i)) j • E j (y (φ i)) := by
    filter_upwards [hyt.eventually (e.open_baseSet.mem_nhds hx)] with i hi
    change y (φ i) ∈ e.baseSet at hi
    have hR (j : ι) : E j (y (φ i)) = R (y (φ i)) (b j) := by
      simp only [R, ContinuousLinearMap.comp_apply, E, FiberBundle.extend]
      rw [e.symmL_apply hi, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    simp_rw [hR, ← map_smul, ← map_sum, OrthonormalBasis.sum_repr]
    simp only [R, u, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hi]
  have hv : v = ∑ j, b.repr v j • E j x := by
    simp only [E, FiberBundle.extend_apply_self, OrthonormalBasis.sum_repr]
  have hc (j : ι) : Tendsto (fun i => b.repr (u (φ i)) j) atTop (𝓝 (b.repr v j)) := by
    simp only [OrthonormalBasis.repr_apply_apply]
    exact tendsto_const_nhds.inner ht
  have hlim (Q : (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ) (hQ : PairRegular Q x) :=
    field_expansion_limit (w := fun i => w (φ i)) hyt E hE hc he hv Q hQ
  refine ⟨v,φ,?_,hφ,hlim⟩
  apply tendsto_nhds_unique (hlim (metricPair g) (metricPair_reg g x))
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hw (φ i)).symm)

end KahlerRigidity.Liu.ParallelComplexStructure
