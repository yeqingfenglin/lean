import KahlerRigidity.HighGrowthInterpolation

/-!
# Finite jet interpolation and point separation

The test function is cut off strictly inside its holomorphic domain.
Both values and differentials agree at every point of the finite set.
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

omit [ConnectedSpace X] [IsManifold (𝓡 (m+1)) ∞ X] in
theorem complex_mvfderiv_congr {f h : X → ℂ} {q : X} (he : f =ᶠ[𝓝 q] h) :
    mvfderiv Iᵣ f q = mvfderiv Iᵣ h q := by
  unfold mvfderiv
  rw [he.mfderiv_eq,he.eq_of_nhds]

theorem jets_of_control
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hctrl : K.JetControl n p)
    {S U : Set X} (hS : S.Finite) (ho : IsOpen U) (hs : S ⊆ U)
    {f : X → ℂ} (hf : MDifferentiableOn Iₙ JC f U) :
    ∃ e : ℕ, ∃ H ∈ O n p e, ∀ q ∈ S, H q = f q ∧ mvfderiv Iᵣ H q = mvfderiv Iᵣ f q := by
  let _ := proper_of_complete hc hd
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨χ,hχ,cχ,sχ,_,h₁,_⟩ := Poincare.Manifold.exists_compact_smooth_cutoff
    (I := Iᵣ) hS.isCompact ho hs
  let ψ (x : X) := (χ x : ℂ) * f x
  have hzero (x : X) (hx : x ∉ tsupport χ) : ψ x = 0 := by
    simp [ψ,image_eq_zero_of_notMem_tsupport hx]
  have hψ : ContMDiff Iᵣ IC ∞ ψ := by
    intro x
    by_cases hx : x ∈ U
    · have hco : ContMDiff Iᵣ IC ∞ (fun y => (χ y : ℂ)) :=
        Complex.ofRealCLM.contDiff.contMDiff.comp hχ
      have hmul : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
      exact hmul.contMDiff.contMDiffAt.comp x ((hco x).prodMk_space
        ((K.smooth_and_linear_on ha ho hf).1.contMDiffAt (ho.mem_nhds hx)))
    apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem
      (show x ∈ (tsupport χ)ᶜ from fun hz => hx (sχ hz))] with z hz
    exact hzero z hz
  have cψ : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact cχ.isCompact
    (fun x hx => Classical.byContradiction (fun hn => hx (hzero x hn)))
  have he (q : X) (hq : q ∈ S) : ψ =ᶠ[𝓝 q] f := by
    filter_upwards [h₁.filter_mono (nhds_le_nhdsSet hq)] with z hz
    simp [ψ,hz]
  have hhol (q : X) (hq : q ∈ S) : ∀ᶠ z in 𝓝 q, MDifferentiableAt Iₙ JC ψ z := by
    filter_upwards [ho.eventually_mem (hs hq),(he q hq).eventuallyEq_nhds] with z hz hz'
    exact (hf.mdifferentiableAt (ho.mem_nhds hz)).congr_of_eventuallyEq hz'
  obtain ⟨e,H,hH,h⟩ := K.interpolation_of_control ha hdim hc hd hb hctrl hS hψ cψ hhol
  exact ⟨e,H,hH,fun q hq =>
    ⟨(h q hq).1.trans (he q hq).eq_of_nhds,(h q hq).2.trans (complex_mvfderiv_congr (he q hq))⟩⟩

theorem high_growth_jets
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    {S U : Set X} (hS : S.Finite) (ho : IsOpen U) (hs : S ⊆ U)
    {f : X → ℂ} (hf : MDifferentiableOn Iₙ JC f U) :
    ∃ e : ℕ, ∃ H ∈ O n p e, ∀ q ∈ S, H q = f q ∧ mvfderiv Iᵣ H q = mvfderiv Iᵣ f q :=
  K.jets_of_control ha hdim hc hd hb
    (K.jet_control_of_threshold ha hdim hc hd hb hsize) hS ho hs hf

end KahlerRigidity.Liu.ParallelComplexStructure
