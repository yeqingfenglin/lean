import KahlerRigidity.EnvelopeUniform
import KahlerRigidity.LocalPSHDerivative
import KahlerRigidity.LocalPSHBarrier

/-!
# A uniform quadratic margin on a complex chart

On a compact subchart the plane trace of the squared Euclidean norm is
uniformly comparable to the metric. Subtracting a small multiple of this
quadratic leaves strict viscosity inequalities for all smooth tests.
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

open ParallelTranslation

open PshLines LocalPSH

theorem compact_trace_upper {S : Set X} (hS : IsCompact S) {f : X → ℝ}
    (hs : ∀ x ∈ S, ContMDiffAt Iᵣ R ∞ f x) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ v, K.planeTrace f x v ≤ B * g.inner x v v := by
  have hunit : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, ∀ v, g.inner x v v = 1 → K.planeTrace f x v ≤ B := by
    by_contra! hn
    choose y hy w hw he using fun j : ℕ => hn ((j:ℝ)+1) (by positivity)
    obtain ⟨x,hx,φ,hφ,hx₀⟩ := hS.tendsto_subseq hy
    obtain ⟨v,ψ,_,hψ,hlim⟩ := unit_vector_subseq g hx₀ (fun i => w (φ i)) (fun i => hw (φ i))
    have h₁ := hlim _ (K.tracePair_reg (hs x hx))
    have h₂ : Tendsto (fun i => (φ (ψ i) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hφ.comp hψ).tendsto_atTop
    obtain ⟨i,hi,hi'⟩ := ((h₁.eventually (gt_mem_nhds
      (lt_add_one (K.tracePair f x v v)))).and
        (h₂.eventually (eventually_ge_atTop (K.tracePair f x v v)))).exists
    rw [Function.comp_apply,K.tracePair_self (hs _ (hy _))] at hi
    linarith only [hi,hi',he (φ (ψ i))]
  obtain ⟨B,hB,h⟩ := hunit
  refine ⟨B,hB,fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,planeTrace,D.hessian_eq_inner_connection_gradient (hs x hx)]
  have hp := g.pos x v hv
  let c := (Real.sqrt (g.inner x v v))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hn : c ^ 2 * g.inner x v v = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have hw : g.inner x (c • v) (c • v) = 1 := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    linarith only [hn]
  have hh := h _ hx _ hw
  rw [K.planeTrace_smul (hs _ hx)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  rw [mul_left_comm,hn,mul_one]
  exact hh

variable {c : OpenPartialHomeomorph X (Fin n → ℂ)}

theorem localChart_bounds (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X)
    (hc : c ∈ atlas E X) {S : Set X} (hS : IsCompact S) (hsub : S ⊆ c.source) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ y ∈ S, ∀ v,
      b * g.inner y v v ≤ K.planeTrace (quadratic ∘ c) y v ∧
      K.planeTrace (quadratic ∘ c) y v ≤ B * g.inner y v v := by
  have hs (y : X) (hy : y ∈ S) : ContMDiffAt Iᵣ R ∞ (quadratic ∘ c) y :=
    quadratic_smooth.contMDiff.contMDiffAt.comp y (K.localChart_differential ha hc (hsub hy)).1
  have ht (y : X) (hy : y ∈ S) (v : TX y) (hv : v ≠ 0) :
      0 < K.planeTrace (quadratic ∘ c) y v := by
    rw [K.planeTrace_coordinates ha hc (hsub hy) quadratic_smooth,quadratic_levi]
    apply mul_pos (by norm_num)
    refine lt_of_le_of_ne (quadratic_nonneg _) ?_
    intro h
    have hz := (quadratic_eq_zero _).mp h.symm
    apply hv
    apply (K.localChart_bijective ha hi hc (hsub hy)).1
    rw [hz,map_zero]
  obtain ⟨b,hb,hl⟩ := K.compact_trace_lower hS hs ht
  obtain ⟨B,hB,hu⟩ := K.compact_trace_upper hS hs
  exact ⟨b,B,hb,hB,fun y hy v => ⟨hl y hy v,hu y hy v⟩⟩

theorem localChart_strict (ha : K.AtlasCompatible n) (hi : RealInverseCharts m n X)
    (hc : c ∈ atlas E X) {U : Set E} (hU : U ⊆ c.target)
    {V : X → ℝ} {ε B α : ℝ} (hα : 0 < α) (hgap : α * B < ε)
    (hupper : ∀ y ∈ c.symm '' U, ∀ v, K.planeTrace (quadratic ∘ c) y v ≤ B * g.inner y v v)
    (htest : ∀ y ∈ c.symm '' U, ∀ φ : X → ℝ, SmoothGerm m φ y →
      IsLocalMax (V - φ) y → ∀ v, ε * g.inner y v v ≤ K.planeTrace φ y v) :
    StrictOn (fun z => V (c.symm z) - α * quadratic z) U := by
  intro z hz F hF hm w hw
  let y := c.symm z
  have hy : y ∈ c.source := c.map_target (hU hz)
  have he : c y = z := c.right_inv (hU hz)
  have hy' : y ∈ c.symm '' U := ⟨z,hz,rfl⟩
  let H := F + α • quadratic
  have hq : ContDiff ℝ ∞ (α • quadratic (n:=n)) := contDiff_const.smul quadratic_smooth
  have hH : ContDiff ℝ ∞ H := hF.add hq
  have hs : SmoothGerm m (H ∘ c) y := by
    filter_upwards [c.open_source.mem_nhds hy] with x hx
    exact hH.contMDiff.contMDiffAt.comp x (K.localChart_differential ha hc hx).1
  have hcy : Tendsto c (𝓝 y) (𝓝 z) := by
    simpa only [he] using (c.continuousAt hy).tendsto
  have hmax : IsLocalMax (V - (H ∘ c)) y := by
    filter_upwards [c.open_source.mem_nhds hy,hcy.eventually hm] with t ht hm'
    simp only [Pi.sub_apply,c.left_inv ht] at hm'
    simp only [Pi.sub_apply,Function.comp_apply,H,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
    change V t - α * quadratic (c t) - F (c t) ≤ V y - α * quadratic z - F z at hm'
    linarith only [hm']
  obtain ⟨v,hv⟩ := (K.localChart_bijective ha hi hc hy).2 w
  have hv' : v ≠ 0 := by
    intro h
    exact hw (hv.symm.trans (by rw [h,map_zero]))
  have h₁ := htest y hy' _ hs hmax v
  have h₂ := hupper y hy' v
  rw [K.planeTrace_coordinates ha hc hy hH,he,hv] at h₁
  rw [K.planeTrace_coordinates ha hc hy quadratic_smooth,he,hv] at h₂
  unfold H at h₁
  rw [leviForm_add (hF.of_le two_le_infty).contDiffAt (hq.of_le two_le_infty).contDiffAt,
    leviForm_smul (quadratic_smooth.of_le two_le_infty).contDiffAt] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hα.le,
    mul_lt_mul_of_pos_right hgap (g.pos y v hv')]

end KahlerRigidity.Liu.ParallelComplexStructure
