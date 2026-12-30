import KahlerRigidity.WeightedCaccioppoliForms

/-!
# Testing the weighted form on the local energy completion

Each compactly supported vector field defines a continuous real
functional of the two components in the Dirichlet energy space. For
fields coming from scalar tests, the sharper norm bound uses only
their first derivatives.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => (EuclideanSpace ℝ (Fin m))
set_option quotPrecheck false in
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
set_option quotPrecheck false in
local notation "IT" => ((𝓡 m).prod 𝓘(ℝ, H))


def pairing (φ : X → ℝ) (V : TM) (a b : X → ℝ) : ℝ :=
  ∫ x, (a x * adjoint D φ V x - b x * adjoint D φ (K.rotate V) x) *
    Real.exp (-φ x) ∂g.volumeMeasure

def weakPair (φ : X → ℝ) (V : TM) (u v : H1Zero D Ω) : ℝ :=
  pairing K φ V (toL2 D Ω u) (toL2 D Ω v)

theorem pairing_eq {φ : X → ℝ} {V : TM} {a b c d : X → ℝ}
    (he : a =ᵐ[g.volumeMeasure] c) (hf : b =ᵐ[g.volumeMeasure] d) :
    pairing K φ V a b = pairing K φ V c d :=
  integral_congr_ae (by filter_upwards [he,hf] with x hx hy; rw [hx,hy])

theorem weakPair_coe (φ : X → ℝ) (V : TM) (a b : EnergyTest D Ω) :
    weakPair K φ V (a : H1Zero D Ω) (b : H1Zero D Ω) = pairing K φ V a b := by
  unfold weakPair
  rw [toL2_coe,toL2_coe]
  exact pairing_eq K a.memLp.coeFn_toLp b.memLp.coeFn_toLp

theorem weakPair_linear {φ : X → ℝ} {V : TM} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hv : ContMDiff Iᵣ IT ∞ (T% V)) (cv : HasCompactSupport V) :
    ∃ L : (H1Zero D Ω × H1Zero D Ω) →L[ℝ] ℝ, ∀ u v, weakPair K φ V u v = L (u,v) := by
  let f := fun x => adjoint D φ V x * Real.exp (-φ x)
  let h := fun x => adjoint D φ (K.rotate V) x * Real.exp (-φ x)
  have hf : MemLp f 2 g.volumeMeasure :=
    ((adjoint_smooth D hφ hv).continuous.mul hφ.continuous.neg.rexp).memLp_of_hasCompactSupport
      (adjoint_support D φ hv cv).mul_right
  have hh : MemLp h 2 g.volumeMeasure :=
    ((adjoint_smooth D hφ (rotate_smooth K hv)).continuous.mul
      hφ.continuous.neg.rexp).memLp_of_hasCompactSupport
        (adjoint_support D φ (rotate_smooth K hv) (rotate_support K cv)).mul_right
  let F := (innerSL ℝ (hf.toLp f)).comp (toL2 D Ω)
  let G := (innerSL ℝ (hh.toLp h)).comp (toL2 D Ω)
  let L : (H1Zero D Ω × H1Zero D Ω) →L[ℝ] ℝ :=
    F.comp (ContinuousLinearMap.fst ℝ _ _) - G.comp (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨L,fun u v => ?_⟩
  change _ = ⟪hf.toLp f,toL2 D Ω u⟫_ℝ - ⟪hh.toLp h,toL2 D Ω v⟫_ℝ
  rw [L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner ..) (L2.integrable_inner ..)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp,hh.coeFn_toLp] with x hx hy
  simp only [Real.inner_apply,hx,hy,f,h]
  ring

theorem weakPair_continuous {φ : X → ℝ} {V : TM} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hv : ContMDiff Iᵣ IT ∞ (T% V)) (cv : HasCompactSupport V) :
    Continuous (fun p : H1Zero D Ω × H1Zero D Ω => weakPair K φ V p.1 p.2) := by
  obtain ⟨L,hL⟩ := weakPair_linear K (Ω := Ω) hφ hv cv
  simp_rw [hL]
  exact L.continuous

theorem weakPair_sub {φ : X → ℝ} {V : TM} (hφ : ContMDiff Iᵣ R ∞ φ)
    (hv : ContMDiff Iᵣ IT ∞ (T% V)) (cv : HasCompactSupport V)
    (u v r s : H1Zero D Ω) :
    weakPair K φ V (u-r) (v-s) = weakPair K φ V u v - weakPair K φ V r s := by
  obtain ⟨L,hL⟩ := weakPair_linear K (Ω := Ω) hφ hv cv
  rw [hL,hL,hL]
  exact map_sub L (u,v) (r,s)

variable [PreconnectedSpace X]

theorem pairing_form {φ a b : X → ℝ} {V : TM} (hφ : ContMDiff Iᵣ R ∞ φ)
    (ha : ContMDiff Iᵣ R ∞ a) (hb : ContMDiff Iᵣ R ∞ b)
    (hv : ContMDiff Iᵣ IT ∞ (T% V)) (cv : HasCompactSupport V) :
    pairing K φ V a b = form g φ (dbar K a b) V := by
  have hj := rotate_smooth K hv
  have cj := rotate_support K cv
  unfold pairing
  simp only [sub_mul]
  rw [integral_sub (integrable_mul_adjoint D hφ ha hv cv)
    (integrable_mul_adjoint D hφ hb hj cj),integral_mul_adjoint D ha hφ hv cv,
    integral_mul_adjoint D hb hφ hj cj,
    ← integral_sub (integrable_paired g hφ ha hv cv) (integrable_paired g hφ hb hj cj)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [dbar,map_add,add_apply,K.skew,D.inner_gradient,D.inner_gradient,rotate]
  ring

theorem weakPair_bound {φ : X → ℝ} (hφ : ContMDiff Iᵣ R ∞ φ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ Ω, Real.exp (-φ x) ≤ C)
    (a b : EnergyTest D Ω) (u v : H1Zero D Ω) :
    (weakPair K φ (dbar K a b) u v)^2 ≤
      (2*C*(‖u‖^2+‖v‖^2)) * (2*C*(‖a‖^2+‖b‖^2)) := by
  have hv := dbar_smooth K a.smooth b.smooth
  have cv := dbar_support K a.hasCompactSupport b.hasCompactSupport
  induction u,v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_le ((weakPair_continuous K hφ hv cv).pow 2) (by fun_prop)
  | ih u v =>
    rw [weakPair_coe,pairing_form K hφ u.smooth v.smooth hv cv,
      Completion.norm_coe,Completion.norm_coe]
    have h := form_cauchy g hφ.continuous hφ.continuous (dbar_smooth K u.smooth v.smooth) hv
      (dbar_support K u.hasCompactSupport v.hasCompactSupport) cv
    rw [show (fun x => 2*φ x-φ x) = φ from funext fun x => by ring] at h
    exact h.trans (mul_le_mul (form_energy_bound K hφ.continuous hC hbound u v)
      (form_energy_bound K hφ.continuous hC hbound a b) (form_nonneg _ _ _) (by positivity))

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
