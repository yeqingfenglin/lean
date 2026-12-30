import KahlerRigidity.WeightedCaccioppoliCompletion

/-!
# Local energy of a smooth approximation

The cutoff error depends on the global weighted mass of the solution
and the unweighted local approximation error. The local upper bound
for the weight multiplies only the latter.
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


def discrepancy (a : EnergyTest D Ω) (u : H1Zero D Ω) (x : X) : ℝ :=
  (a x - toL2 D Ω u x)^2

theorem discrepancy_bound (a : EnergyTest D Ω) (u : H1Zero D Ω) :
    Integrable (discrepancy a u) g.volumeMeasure ∧
    (∫ x, discrepancy a u x ∂g.volumeMeasure) ≤ ‖(a : H1Zero D Ω) - u‖^2 := by
  let F := toL2 D Ω ((a : H1Zero D Ω)-u)
  have h : discrepancy a u =ᵐ[g.volumeMeasure] fun z => ⟪F z,F z⟫_ℝ := by
    unfold F
    rw [map_sub,toL2_coe]
    filter_upwards [Lp.coeFn_sub (testToL2 D Ω a) (toL2 D Ω u),a.memLp.coeFn_toLp]
      with x hx ha
    rw [hx,Real.inner_apply,Pi.sub_apply,show (testToL2 D Ω a) x = a x from ha,
      discrepancy,pow_two]
  refine ⟨(L2.integrable_inner F F (𝕜 := ℝ)).congr h.symm,?_⟩
  rw [integral_congr_ae h,← L2.inner_def,real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toL2_le _) _

variable {φ χ : X → ℝ} {f : X → ℂ}

private theorem numerical_error (a b u v z w C B : ℝ)
    (hz : 0 ≤ z) (hB : z ≤ B) (hw : 0 < w) (hC : w ≤ C) :
    (a^2+b^2)*z*w ≤
      2*B*C*((a-u)^2+(b-v)^2) + 2*((u^2+v^2)*z*w) := by
  have hb := hz.trans hB
  have h : a^2+b^2 ≤ 2*((a-u)^2+(b-v)^2)+2*(u^2+v^2) := by
    nlinarith only [sq_nonneg (a-2*u),sq_nonneg (b-2*v)]
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hz) hw.le
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB
    (show 0 ≤ (a-u)^2+(b-v)^2 by positivity)) hw.le
  linarith only [h',hh,mul_le_mul_of_nonneg_left hC
    (show 0 ≤ 2*B*((a-u)^2+(b-v)^2) by positivity)]

theorem localized_energy (hφ : ContMDiff Iᵣ R ∞ φ) (hχ : ContMDiff Iᵣ R ∞ χ)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ z ∈ tsupport χ, Real.exp (-φ z) ≤ C)
    (hd : ∀ z, g.inner z (D.gradient χ z) (D.gradient χ z) ≤ B)
    {F : X → ℝ} (hf : Integrable F g.volumeMeasure) (hn : ∀ z, 0 ≤ F z)
    (hcost : ∀ z ∈ tsupport χ, ‖f z‖^2 * g.inner z (D.gradient χ z) (D.gradient χ z) *
      Real.exp (-φ z) ≤ F z)
    (u v : H1Zero D Ω) (hu : ∀ᵐ z ∂g.volumeMeasure, z ∈ tsupport χ →
      toL2 D Ω u z = (f z).re ∧ toL2 D Ω v z = (f z).im)
    (a b : EnergyTest D Ω) :
    let U := dbar K a b
    let V := dbar K (a.mulSmooth χ hχ) (b.mulSmooth χ hχ)
    let W := dbar K ((a.mulSmooth χ hχ).mulSmooth χ hχ) ((b.mulSmooth χ hχ).mulSmooth χ hχ)
    form g φ V V ≤ form g φ U W +
      (2*B*C*(‖(a : H1Zero D Ω)-u‖^2+‖(b : H1Zero D Ω)-v‖^2) +
        2*(∫ z, F z ∂g.volumeMeasure)) := by
  intro U V W
  let A := a.mulSmooth χ hχ
  let A' := A.mulSmooth χ hχ
  let T := b.mulSmooth χ hχ
  let T' := T.mulSmooth χ hχ
  have hU := dbar_smooth K a.smooth b.smooth
  have hV := dbar_smooth K A.smooth T.smooth
  have hW := dbar_smooth K A'.smooth T'.smooth
  have ih := form_integrable g hφ.continuous hV hV
    (dbar_support K A.hasCompactSupport T.hasCompactSupport)
  have ij := form_integrable g hφ.continuous hU hW
    (dbar_support K A'.hasCompactSupport T'.hasCompactSupport)
  obtain ⟨i₁,h₁⟩ := discrepancy_bound a u
  obtain ⟨i₂,h₂⟩ := discrepancy_bound b v
  have i₃ : Integrable (fun z => discrepancy a u z + discrepancy b v z) g.volumeMeasure :=
    i₁.add i₂
  have i₄ : Integrable (fun z => 2*B*C * (discrepancy a u z + discrepancy b v z) +
      2 * F z) g.volumeMeasure :=
    (i₃.const_mul _).add (hf.const_mul _)
  apply le_trans _ (add_le_add le_rfl
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)) le_rfl))
  unfold form
  rw [← integral_add i₁ i₂,← integral_const_mul,← integral_const_mul,
    ← integral_add (i₃.const_mul _) (hf.const_mul _)]
  have ij' : Integrable (fun z => g.inner z (U z) (W z) * Real.exp (-φ z)) g.volumeMeasure := ij
  rw [← integral_add ij' i₄]
  apply integral_mono_ae ih (ij'.add i₄)
  filter_upwards [hu] with z hz
  change g.inner z (V z) (V z) * _ ≤ g.inner z (U z) (W z) * _ + _
  have hE : g.inner z (V z) (V z) = g.inner z (U z) (W z) +
      (a z^2 + b z^2) * g.inner z (D.gradient χ z) (D.gradient χ z) :=
    localization_identity K hχ a.smooth b.smooth z
  rw [hE,add_mul]
  apply add_le_add le_rfl
  by_cases hs : z ∈ tsupport χ
  · have he : ‖f z‖^2 = (f z).re^2+(f z).im^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
    simp only [discrepancy,(hz hs).1,(hz hs).2]
    have hh := hcost z hs
    rw [he] at hh
    exact (numerical_error _ _ _ _ _ _ _ _ (inner_nonneg g _ _) (hd z)
      (Real.exp_pos _) (hw z hs)).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hh (by norm_num)))
  · simp only [D.gradient_eq_zero_of_notMem_tsupport hs,map_zero,mul_zero,zero_mul,discrepancy]
    have hz' := hn z
    positivity

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
