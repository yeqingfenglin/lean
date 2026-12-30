import KahlerRigidity.GlobalPoleTrace
import KahlerRigidity.GlobalPoleMetric
import PoincareLib.Geometry.Manifold.ContDiff.CompactCutoff

/-!
# Compactly supported modification of a logarithmic pole

The smooth argument of the logarithm equals the squared coordinate norm
near the center and one off the chart. A second cutoff correction will
make the regularized functions identically zero off the prescribed set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "J₀" => 𝓘(ℝ, Fin n → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin n → ℂ)
local notation "TX" => TangentSpace (𝓡 m)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open ParallelTranslation LocalPSH PshLines


/-- Smooth data for a logarithmic pole supported in a prescribed open
set. The scale and support are fixed before the regularization parameter
is chosen. -/
structure PoleData (p : X) (U : Set X) where
  Q : X → ℝ
  φ : X → ℝ
  S : Set X
  compact : IsCompact S
  subset : S ⊆ U
  smooth : ContMDiff Iᵣ R ∞ Q
  cutoff : ContMDiff Iᵣ R ∞ φ
  range : ∀ x, φ x ∈ Icc (-1) 0
  nonneg : ∀ x, 0 ≤ Q x
  pos : ∀ x, x ≠ p → 0 < Q x
  outside : ∀ x ∉ S, Q x = 1 ∧ φ x = -1
  r : ℝ
  radius : 0 < r
  A : ℝ
  scale : 0 < A
  near : ∀ x ∈ ball p r, φ x = 0 ∧ A⁻¹ * dist x p ^ 2 ≤ Q x ∧ Q x ≤ A * dist x p ^ 2
  trace : ∀ x ∈ ball p r, ∀ ε : ℝ, 0 < ε → ∀ v,
    0 ≤ K.planeTrace (fun y => Real.log (ε + Q y)) x v

theorem exists_pole_data [SecondCountableTopology X]
    (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (p : X) {U : Set X} (hU : IsOpen U) (hp : p ∈ U) : Nonempty (K.PoleData p U) := by
  let c := chartAt E p
  have hc : c ∈ atlas E X := chart_mem_atlas _ _
  have hp' : p ∈ c.source := mem_chart_source _ _
  obtain ⟨χ,hχ,hcomp,hsupp,hχ₀,hχ₁,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I:=Iᵣ) (isCompact_singleton (x:=p)) (hU.inter c.open_source)
      (singleton_subset_iff.mpr ⟨hp,hp'⟩)
  let q := fun z => quadratic (z-c p)
  let Q := fun x => χ x * q (c x) + (1 - χ x)
  have hq : ContDiff ℝ ∞ q := quadratic_smooth.comp (contDiff_id.sub contDiff_const)
  have hQ : ContMDiff Iᵣ R ∞ Q := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hcx := (K.localChart_differential ha hc (hsupp hx).2).1
      exact ((hχ x).mul (hq.contMDiff.contMDiffAt.comp x hcx)).add
        (contMDiffAt_const.sub (hχ x))
    · have he : Q =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [Q,show χ y = 0 from hy]
      exact contMDiffAt_const.congr_of_eventuallyEq he
  have hn (x : X) : 0 ≤ Q x := add_nonneg
    (mul_nonneg (hχ₀ x).1 (quadratic_nonneg _)) (sub_nonneg.mpr (hχ₀ x).2)
  have hpos (x : X) (hx : x ≠ p) : 0 < Q x := by
    rcases (hχ₀ x).2.eq_or_lt with he|hlt
    · have hs : x ∈ tsupport χ := subset_tsupport _ (show χ x ≠ 0 by rw [he]; norm_num)
      have hne : c x - c p ≠ 0 :=
        fun h => hx (c.injOn (hsupp hs).2 hp' (sub_eq_zero.mp h))
      have h : 0 < q (c x) := lt_of_le_of_ne (quadratic_nonneg _)
        (fun hz => hne ((quadratic_eq_zero _).mp hz.symm))
      simpa [Q,he] using h
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hχ₀ x).1 (quadratic_nonneg _))
      (sub_pos.mpr hlt)
  obtain ⟨A,hA,hmetric⟩ := K.pole_chart_control ha hi hd p
  have hone : ∀ᶠ x in 𝓝 p, χ x = 1 :=
    hχ₁.filter_mono (nhds_le_nhdsSet (mem_singleton p))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hone.and hmetric)
  have hloc (x : X) (hx : x ∈ ball p r) : Q x = q (c x) := by
    simp [Q,(hsub hx).1]
  refine ⟨⟨Q,fun x => χ x - 1,tsupport χ,hcomp,hsupp.trans inter_subset_left,
    hQ,hχ.sub contMDiff_const,?_,hn,hpos,?_,r,hr,A,hA,?_,?_⟩⟩
  · intro x
    constructor <;> linarith [(hχ₀ x).1,(hχ₀ x).2]
  · intro x hx
    simp [Q,image_eq_zero_of_notMem_tsupport hx]
  · intro x hx
    rw [(hsub hx).1,sub_self,hloc x hx]
    exact ⟨rfl,(hsub hx).2⟩
  · intro x hx ε hε v
    have hxs : x ∈ tsupport χ :=
      subset_tsupport _ (show χ x ≠ 0 by rw [(hsub hx).1]; norm_num)
    have he : (fun y => Real.log (ε + Q y)) =ᶠ[𝓝 x]
        (fun y => Real.log (ε + quadratic (c y - c p))) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [hloc y hy]
    rw [K.planeTrace_local he]
    exact K.pole_chart_trace ha hc (hsupp hxs).2 (c p) hε v

end KahlerRigidity.Liu.ParallelComplexStructure
