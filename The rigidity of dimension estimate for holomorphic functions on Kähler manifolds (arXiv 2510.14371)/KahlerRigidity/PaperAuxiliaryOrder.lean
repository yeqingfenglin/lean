import KahlerRigidity.PaperAuxiliaryCover
import KahlerRigidity.PaperAuxiliaryEuclidean

/-!
# The Poincaré–Siegel map as a map to Euclidean growth functions

We collect the homogeneous Taylor terms explicitly, identify their
coefficients and verify the remainder in the input chart. This also
records the bound on the order using the infimum over real exponents.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Filter MvPolynomial
open scoped Topology ContDiff Manifold

namespace KahlerRigidity

open PoincareMT Liu

namespace AnalyticCoordinates

variable {n d k : ℕ} {X : Type*} [MetricSpace X] {A : Subalgebra ℂ (X → ℂ)}
  {p : X} (c : AnalyticCoordinates (Fin n) A p)

open private eval_piece hasSeries series piece from KahlerRigidity.Taylor

/-- The Taylor polynomial through degree d. -/
def truncated (d : ℕ) : A →ₗ[ℂ] MvPolynomial (Fin n) ℂ :=
  ∑ j ∈ Finset.range (d+1), c.term j

theorem truncated_degree (f : A) (d : ℕ) : (c.truncated d f).totalDegree ≤ d := by
  rw [truncated,LinearMap.sum_apply]
  apply totalDegree_finsetSum_le
  intro j hj
  exact (c.homogeneous f j).totalDegree_le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

theorem truncated_coeff (f : A) {b : Fin n →₀ ℕ} (hb : weight b ≤ d) :
    coeff b (c.truncated d f) = c.taylor b f := by
  rw [truncated,LinearMap.sum_apply,coeff_sum,Finset.sum_eq_single_of_mem
    (weight b) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hb))]
  · rfl
  intro j _ hj
  exact (c.homogeneous f j).coeff_eq_zero (Ne.symm hj)

/-- Definition 2.3, including the Taylor remainder in the centered coordinates. -/
theorem truncated_remainder (f : A) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      ‖f.val (c.param z) - eval z (c.truncated d f)‖ ≤ M * ‖z‖^(d+1) := by
  have hs (z : Fin n → ℂ) : (series c f).partialSum (d+1) z = eval z (c.truncated d f) := by
    rw [truncated,LinearMap.sum_apply,map_sum]
    change (∑ j ∈ Finset.range (d+1), series c f j (fun _ => z)) = _
    exact Finset.sum_congr rfl fun j _ => (eval_piece c f _ _).symm
  obtain ⟨M,hM,h⟩ := ((hasSeries c f).isBigO_sub_partialSum_pow (d+1)).exists_nonneg
  refine ⟨M,hM,?_⟩
  filter_upwards [h.bound] with z hz
  simpa only [zero_add, hs,Function.comp_apply,norm_pow,norm_norm] using hz

theorem evaluated_mem (f : A) (d : ℕ) :
    (fun z : EuclideanSpace ℂ (Fin n) => eval z (c.truncated d f)) ∈ euclideanSpaceO (n:=n) 0 d := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
  refine mem_growthSpace.mpr ⟨mdifferentiable_iff_differentiable.mpr ?_,
    (growth_of_polynomial (c.truncated_degree f d)).comp_lipschitz e.lipschitz (map_zero e)⟩
  exact ((AnalyticOnNhd.eval_mvPolynomial (c.truncated d f)).contDiff
    (n:=1) |>.differentiable one_ne_zero).comp e.differentiable

/-- The Poincaré–Siegel map with its function-space target. -/
def poincareSiegel (d : ℕ) : growthSpace A p d →ₗ[ℂ] euclideanSpaceO (n:=n) 0 d where
  toFun f := ⟨_,c.evaluated_mem ⟨f.val,f.property.1⟩ d⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    let u : A := ⟨f.val,f.property.1⟩
    let v : A := ⟨g.val,g.property.1⟩
    change eval z (c.truncated d (u+v)) = eval z (c.truncated d u) + eval z (c.truncated d v)
    rw [map_add,map_add]
  map_smul' a f := by
    apply Subtype.ext
    funext z
    let u : A := ⟨f.val,f.property.1⟩
    change eval z (c.truncated d (a • u)) = a • eval z (c.truncated d u)
    rw [map_smul,smul_eval,smul_eq_mul]

theorem poincareSiegel_injective (ho : OrderBound p c.taylor) (d : ℕ) :
    Function.Injective (c.poincareSiegel d) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  let u : A := ⟨f.val,f.property.1⟩
  have he : c.truncated d u = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero]
    exact congrFun (congrArg Subtype.val hf) (WithLp.toLp 2 z)
  by_contra hne
  have hu : u ≠ 0 := fun h =>
    hne (Subtype.ext (congrArg (fun a : A => a.val) h))
  obtain ⟨b,hb,hb'⟩ := ho u hu d (HasGrowth.mem_exponents f.property.2)
  apply hb'
  rw [←c.truncated_coeff u (Nat.cast_le.mp hb),he,coeff_zero]

theorem le_degree (ho : OrderBound p c.taylor) {f : A} (hg : (exponents p f.val).Nonempty)
    (hk : HasOrder c.taylor f k) : (k:ℝ) ≤ sInf (exponents p f.val) := by
  have hn : f ≠ 0 := by
    obtain ⟨b,_,h⟩ := hk.2
    exact fun he => h (he ▸ map_zero (c.taylor b))
  apply le_csInf hg
  intro t ht
  obtain ⟨b,hb,hb'⟩ := ho f hn t ht
  exact (Nat.cast_le.mpr (le_of_not_gt (fun h => hb' (hk.1 _ h)))).trans hb

end AnalyticCoordinates

namespace Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Theorem 2.4. The order bound uses the actual infimum defining
the degree. The final two clauses use the Euclidean function space. -/
theorem theorem_2_4 (ha : K.AtlasCompatible n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (p : X) (d : ℕ) :
    (∀ (f : holomorphicAlgebra n (X:=X)), (exponents p f.val).Nonempty →
      ∀ k, HasOrder (K.coordinates ha hd p).taylor f k → (k:ℝ) ≤ sInf (exponents p f.val)) ∧
    Function.Injective ((K.coordinates ha hd p).poincareSiegel d) ∧
    Module.finrank ℂ (O n p d) ≤ Module.finrank ℂ (euclideanSpaceO (n:=n) 0 d) := by
  let c := K.coordinates ha hd p
  have ho := K.orderBound_complete ha hc hd hb p
  refine ⟨fun _ hg _ hk => c.le_degree ho hg hk,c.poincareSiegel_injective ho d,?_⟩
  rw [euclideanSpaceO_dimension]
  exact K.dimension_le_complete ha hc hd hb p d

end Liu.ParallelComplexStructure

end KahlerRigidity
