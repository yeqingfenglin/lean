import KahlerRigidity.VectorHolomorphicPair
import KahlerRigidity.VectorEnergyComponent

/-!
# Interior representatives of scalar contractions

A compact extension of the two components of a local holomorphic
function suffices to obtain finite global mass. Only their values
and derivatives on the given open subset enter the equation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : (y : X) → TangentSpace (𝓡 m) y} {θ : X → ℝ} {x : X}

open UniformWeight

variable (B : MeasurableFrame g) {a b : X → ℝ} {Ω U : Set X}

theorem action_mem (D : LeviCivitaData g) (hθ : ContMDiff Iᵣ R ∞ θ)
    (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (ha : ContMDiff Iᵣ R ∞ a) (ca : HasCompactSupport a) :
    MemLp (fun x => mvfderiv Iᵣ a x (V x)) 2 g.volumeMeasure := by
  let Z := (Real.exp ∘ θ) • D.gradient a
  have hZ : ContMDiff Iᵣ IT ∞ (T% Z) := fun x =>
    (Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hθ x)).smul_section (D.contMDiff_gradient ha x)
  have cZ : HasCompactSupport Z := by
    refine HasCompactSupport.of_support_subset_isCompact ca.isCompact fun x hx => ?_
    by_contra hn
    exact hx (by simp [Z,D.gradient_eq_zero_of_notMem_tsupport hn])
  refine MemLp.ae_eq ?_ (weighted_component_mem B hθ.continuous hu hZ cZ)
  filter_upwards with x
  simp only [Z,Pi.smul_apply',Function.comp_apply,map_smul,smul_eq_mul,
    g.symm x (V x) (D.gradient a x),D.inner_gradient]
  rw [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

variable [ProperSpace X] [PreconnectedSpace X]

open private mvfderiv_part from KahlerRigidity.LiuPluriharmonic

theorem WeakHolomorphic.action_smooth (hm : 0 < m)
    (hθ : ContMDiff Iᵣ R ∞ θ) (hu : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hweak : WeakHolomorphic K θ V) (ho : IsOpen Ω)
    (hU : IsOpen U) (hC : IsCompact (closure U)) (hs : closure U ⊆ Ω)
    {f : X → ℂ} (hf : ContMDiffOn Iᵣ 𝓘(ℝ, ℂ) ∞ f Ω)
    (hl : ∀ x ∈ Ω, ∀ v, mvfderiv Iᵣ f x (K.J x v) = Complex.I * mvfderiv Iᵣ f x v) :
    ∃ F : X → ℂ, (F =ᵐ[g.volumeMeasure.restrict U] fun x => mvfderiv Iᵣ f x (V x)) ∧
      ContMDiff Iᵣ 𝓘(ℝ, ℂ) ∞ F ∧
      ∀ x ∈ U, ∀ v, mvfderiv Iᵣ F x (K.J x v) = Complex.I * mvfderiv Iᵣ F x v := by
  obtain ⟨S,hS,hUS,hc,hsub⟩ := buffer_open hC ho hs
  obtain ⟨a,ha,ca,ea⟩ := weight_extension ho (smooth_parts_on hf).1 hc hsub
  obtain ⟨b,hb,cb,eb⟩ := weight_extension ho (smooth_parts_on hf).2 hc hsub
  have hcr : CRPair K S a b := by
    intro x hx v
    rw [Poincare.mvfderiv_eq_of_eventuallyEq (ea x (subset_closure hx)),
      Poincare.mvfderiv_eq_of_eventuallyEq (eb x (subset_closure hx))]
    exact K.isCR_of_mvfderiv_on ho hf hl x (hsub (subset_closure hx)) v
  let G : X → ℂ := fun x => (mvfderiv Iᵣ a x (V x) : ℂ) + Complex.I * (mvfderiv Iᵣ b x (V x) : ℂ)
  have hmG : MemLp G 2 g.volumeMeasure := by
    have h₁ := Complex.ofRealCLM.comp_memLp' (action_mem B D hθ hu ha ca)
    have h₂ := Complex.ofRealCLM.comp_memLp' (action_mem B D hθ hu hb cb)
    exact h₁.add (h₂.const_mul Complex.I)
  have he : ClosedOn K S G := by
    intro W hW cW sW
    simp only [G,Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
      Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
    exact WeakHolomorphic.pairing K hθ hweak hS ha hb hcr hW cW sW
  obtain ⟨F,hF,hreg,hlin⟩ := he.smooth_interior K hm hS hc hmG hU hC hUS
  refine ⟨F,?_,hreg,hlin⟩
  filter_upwards [hF,ae_restrict_mem hU.measurableSet] with x hx hxU
  have hxS := subset_closure (hUS (subset_closure hxU))
  have hf' := hf.contMDiffAt (ho.mem_nhds (hsub hxS))
  rw [hx]
  unfold G
  rw [Poincare.mvfderiv_eq_of_eventuallyEq (ea x hxS),
    Poincare.mvfderiv_eq_of_eventuallyEq (eb x hxS)]
  change (mvfderiv Iᵣ (Complex.reCLM ∘ f) x (V x) : ℂ) +
    Complex.I * (mvfderiv Iᵣ (Complex.imCLM ∘ f) x (V x) : ℂ) = _
  rw [mvfderiv_part hf',mvfderiv_part hf',mul_comm,Complex.reCLM_apply,
    Complex.imCLM_apply,Complex.re_add_im]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
