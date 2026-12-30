import KahlerRigidity.JetGerm
import KahlerRigidity.JetLimit
import KahlerRigidity.UniformWeightBridge

/-!
# Local limits and exact interpolation in a fixed polynomial growth space
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding UniformWeight

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


local notation "IC" => 𝓘(ℝ, ℂ)
local notation "JC" => 𝓘(ℂ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

theorem jet_tendsto_of_lower
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hlower : ∃ a : ℝ, 0 < a ∧ ∀ q : X, ∀ r : ℝ, 0 < r →
      a * r^(2*n) ≤ (g.volumeMeasure (ball q r)).toReal)
    {ψ : X → ℂ} (hψ : ContMDiff Iᵣ IC ∞ ψ)
    {q : X} (hq : ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC ψ z)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ → X → ℂ} {φ : ℝ → X → ℝ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ holomorphicAlgebra n ∧
        WeightedBound g.volumeMeasure (H r - ψ) (φ r) M)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ ball q (4*r),
        Real.exp (φ r z) ≤ C * r^(2*(n+2))) :
    Tendsto (fun r => H r q) (𝓝[>] 0) (𝓝 (ψ q)) ∧
      ∀ v, Tendsto (fun r => mvfderiv Iᵣ (H r) q v) (𝓝[>] 0) (𝓝 (mvfderiv Iᵣ ψ q v)) := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨a,h₁,h₂⟩ := hlower
  obtain ⟨C,hC,hp⟩ := hp
  have h := complex_jet_limit D (by omega) (n := n) (by omega) hc hd
    (K.ricci_nonneg hb) h₁ h₂ (mul_nonneg hC.le hM) (q := q) (f := fun r => H r - ψ)
  have hlim : Tendsto (fun r => (H r - ψ) q) (𝓝[>] 0) (𝓝 0) ∧
      ∀ v, Tendsto (fun r => mvfderiv Iᵣ (H r - ψ) q v) (𝓝[>] 0) (𝓝 0) := by
    apply h
    filter_upwards [hh,hp,harmonic_difference K ha hq,self_mem_nhdsWithin] with r hr hpr hΔ hr₀
    change 0 < r at hr₀
    have hs := (K.smooth_and_linear ha hr.1).1.sub hψ
    refine ⟨hs,hΔ _ hr.1,?_⟩
    refine (hr.2.local_mass hs.continuous q (4*r) ?_ hpr).trans_eq (by ring)
    positivity
  constructor
  · simpa only [Pi.sub_apply,sub_add_cancel,zero_add] using hlim.1.add_const (ψ q)
  · intro v
    have ht := (hlim.2 v).add_const (mvfderiv Iᵣ ψ q v)
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [hh] with r hr
    have hH := (K.smooth_and_linear ha hr.1).1 q
    rw [mvfderiv_sub (hH.mdifferentiableAt (by simp)) ((hψ q).mdifferentiableAt (by simp)),
      sub_apply,sub_add_cancel]

theorem jet_tendsto
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    {ψ : X → ℂ} (hψ : ContMDiff Iᵣ IC ∞ ψ)
    {q : X} (hq : ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC ψ z)
    {M : ℝ} (hM : 0 ≤ M) {H : ℝ → X → ℂ} {φ : ℝ → X → ℝ}
    (hh : ∀ᶠ r : ℝ in 𝓝[>] 0, H r ∈ holomorphicAlgebra n ∧
        WeightedBound g.volumeMeasure (H r - ψ) (φ r) M)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ ball q (4*r),
        Real.exp (φ r z) ≤ C * r^(2*(n+2))) :
    Tendsto (fun r => H r q) (𝓝[>] 0) (𝓝 (ψ q)) ∧
      ∀ v, Tendsto (fun r => mvfderiv Iᵣ (H r) q v) (𝓝[>] 0) (𝓝 (mvfderiv Iᵣ ψ q v)) :=
  K.jet_tendsto_of_lower ha hdim hc hd hb
    (K.uniform_volume_lower ha hdim hc hd hb hsize) hψ hq hM hh hp

end KahlerRigidity.Liu.ParallelComplexStructure
