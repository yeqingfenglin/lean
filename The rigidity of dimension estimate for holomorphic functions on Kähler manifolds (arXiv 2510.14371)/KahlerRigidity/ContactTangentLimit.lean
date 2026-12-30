import KahlerRigidity.ContactTangentChart
import KahlerRigidity.ContactTangentFrame

/-! # Limiting bisectional null directions from sharp maximum points -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 m)
local notation "I₀" => 𝓡 m
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Cₙ" => (Fin n → ℂ)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open ContactFrame
open private scaled_differences from KahlerRigidity.NullTangent

variable [ChartedSpace (Fin n → ℂ) X]

/-- Vanishing of all bisectional terms at the contact gradient. -/
def ContactRadius (n d : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∀ (p : X) (f : X → ℂ) (C : ℝ), f ∈ holomorphicAlgebra n → 0 < C →
    (∀ y, ‖f y‖ ≤ C * dist p y ^ d) → ∀ x, p ≠ x → ‖f x‖ = C * dist p x ^ d →
    ∀ w, D.curvatureTensor x
      (D.gradient (fun y => (2 * (d : ℝ))⁻¹ * (Real.log (‖f y‖ ^ 2) - Real.log (C ^ 2))) x)
      (K.J x (D.gradient (fun y => (2 * (d : ℝ))⁻¹ *
        (Real.log (‖f y‖ ^ 2) - Real.log (C ^ 2))) x)) w (K.J x w) = 0

omit [IsManifold (𝓡 m) ∞ X] [ChartedSpace (Fin n → ℂ) X] in
private theorem contact_frame_jet
    {B : OpenPartialHomeomorph E X} (hB : B.MDifferentiable I₀ I₀)
    (h0 : (0 : E) ∈ B.source) {p : X} (hp : B 0 = p)
    {c : X → Cₙ} (hs : ContMDiffAt I₀ 𝓘(ℝ,Cₙ) ∞ c p) :
    HasFDerivAt (c ∘ B) ((mvfderiv I₀ c p).comp (frame B p)) 0 := by
  subst p
  have hc := hs.mdifferentiableAt (by simp)
  have he := hB.mdifferentiableAt h0
  have h := mdifferentiableAt_iff_differentiableAt.mp (hc.comp 0 he)
  have hcomp := mfderiv_comp 0 hc he
  rw [mfderiv_eq_fderiv] at hcomp
  have heq : ((mvfderiv I₀ c (B 0)).comp (frame B (B 0))) = fderiv ℝ (c ∘ B) 0 := by
    rw [hcomp]
    ext v i
    rw [ContinuousLinearMap.comp_apply,frame_apply hB h0]
    rfl
  rw [heq]
  exact h.hasFDerivAt

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

/-- At an exact power bound, a sequence of maximizers approaches the
pole in a nonzero direction on which all bisectional curvatures vanish. -/
theorem contact_tangent_of_power_bound
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hradius : K.ContactRadius n d)
    {p : X} {f : X → ℂ} {C : ℝ}
    (hf : f ∈ holomorphicAlgebra n) (hpos : 1 ≤ d) (hC : 0 < C)
    (hbound : ∀ x, ‖f x‖ ≤ C * dist p x ^ d)
    (hsphere : ∀ r : ℝ, 0 < r → ∃ x, dist p x = r ∧ ‖f x‖ = C * r ^ d) :
    ∃ (u : T p) (x : ℕ → X) (r : ℕ → ℝ),
      u ≠ 0 ∧ (∀ w, D.curvatureTensor p u (K.J p u) w (K.J p w) = 0) ∧
      Tendsto x atTop (𝓝 p) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, 0 < r i ∧ dist p (x i) = r i ∧ ‖f (x i)‖ = C * r i ^ d) ∧
      ∀ c : X → Cₙ, ContMDiffAt I₀ 𝓘(ℝ,Cₙ) ∞ c p →
        Tendsto (fun i => (r i : ℂ)⁻¹ • (c (x i) - c p)) atTop
          (𝓝 (mvfderiv I₀ c p u)) := by
  obtain ⟨B,R,hR,h0,hp,hB,hBi,hg,hmajor,hs⟩ := ContactFrame.chart D hc hd p
  have hBd : B.MDifferentiable I₀ I₀ :=
    ⟨hB.mdifferentiableOn (by simp),hBi.mdifferentiableOn (by simp)⟩
  obtain ⟨hsf,_⟩ := K.smooth_and_linear ha hf
  let r : ℕ → ℝ := fun i => R / 2 * (1 / (i + 1 : ℝ))
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  have hrR (i : ℕ) : r i < R := by
    have h : 1 / (i + 1 : ℝ) ≤ 1 := by
      apply (div_le_one (by positivity : 0 < (i + 1 : ℝ))).mpr
      simp
    exact (mul_le_of_le_one_right (half_pos hR).le h).trans_lt (half_lt_self hR)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := R / 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex (i : ℕ) : ∃ v ∈ B.source, dist p (B v) = r i ∧ ‖f (B v)‖ = C * r i ^ d ∧
      ‖v‖ = r i := by
    obtain ⟨x,hx,hfx⟩ := hsphere _ (hr i)
    obtain ⟨v,hv,rfl,hn⟩ := hs x (hx.trans_lt (hrR i))
    exact ⟨v,hv,hx,hfx,hn.symm.trans hx⟩
  choose v hv hx hfx hvn using hex
  let x := fun i => B (v i)
  let a := fun i => (r i)⁻¹ • v i
  have hz (i : ℕ) (w : T (x i)) :
      D.curvatureTensor (x i) (frame B (x i) (a i))
        (K.J (x i) (frame B (x i) (a i))) w (K.J (x i) w) = 0 := by
    have hne : v i ≠ 0 := norm_pos_iff.mp ((hr i).trans_eq (hvn i).symm)
    have hpx : p ≠ B (v i) := dist_pos.mp ((hr i).trans_eq (hx i).symm)
    have he : ‖f (B (v i))‖ = C * dist p (B (v i)) ^ d := by rw [hx,hfx]
    have hh := hradius p f C hf hC hbound _ hpx he w
    rw [ContactFrame.gradient D hB hBi hg hmajor hsf hpos hC hbound
      (hv i) hne ((hx i).trans (hvn i).symm) he, hvn,
      map_smul (K.J (B (v i))), D.curvatureTensor_smul_first, D.curvatureTensor_smul_second] at hh
    have ht : (r i)⁻¹ ≠ 0 := inv_ne_zero (hr i).ne'
    dsimp only [x,a]
    rw [frame_apply hBd (hv i)]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht)).resolve_left ht
  have ha' (i : ℕ) : a i ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hr i)).le,hvn,inv_mul_cancel₀ (hr i).ne']
  obtain ⟨u,hu,φ,hφ,ht⟩ := (isCompact_sphere _ _).tendsto_subseq ha'
  rw [Metric.mem_sphere,dist_zero_right] at hu
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq hu.symm)
  have hne : frame B p u ≠ 0 := by
    rw [← hp,frame_apply hBd h0]
    intro he
    apply hu0
    apply hBd.mfderiv_injective h0
    rw [he,map_zero]
  have hx0 : Tendsto x atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr0.eventually (gt_mem_nhds hε)] with i hi
    rw [dist_comm]
    exact (hx i).trans_lt hi
  have hp' : p ∈ B.target := hp ▸ B.map_source h0
  refine ⟨frame B p u,x ∘ φ,r ∘ φ,hne,
    null_frame_limit K hBd hBi hp' (hx0.comp hφ.tendsto_atTop) ht (fun i => hz (φ i)),
    hx0.comp hφ.tendsto_atTop,hr0.comp hφ.tendsto_atTop,
    fun i => ⟨hr _,hx _,hfx _⟩,?_⟩
  intro c hc'
  have hj := contact_frame_jet hBd h0 hp hc'
  have hlim := scaled_differences hj (fun i => hr (φ i)) (hr0.comp hφ.tendsto_atTop) ht
  apply hlim.congr'
  filter_upwards with i
  simp only [Function.comp_apply,x,a,smul_inv_smul₀ (hr _).ne',hp,
    ← Complex.ofReal_inv,Complex.coe_smul]

end KahlerRigidity.Liu.ParallelComplexStructure
