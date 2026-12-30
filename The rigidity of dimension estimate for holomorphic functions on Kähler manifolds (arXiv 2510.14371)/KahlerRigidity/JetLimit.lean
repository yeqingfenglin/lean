import KahlerRigidity.JetMean
import KahlerRigidity.JetInterpolation

/-!
# Convergence of complex first jets at a logarithmic pole

The factor n+2 in the pole gives a quadratic error in the values
and a first-order error in the derivatives.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)

local notation "IC" => 𝓘(ℝ, ℂ)

theorem complex_jet_limit (D : LeviCivitaData g) [ProperSpace X]
    (hm : 0 < m) (hn : 0 < n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hric : ∀ x v, 0 ≤ D.ricci x v v)
    {a : ℝ} (ha : 0 < a)
    (hvol : ∀ (x : X) (r : ℝ), 0 < r → a*r^(2*n) ≤ g.volumeMeasure.real (ball x r))
    {M : ℝ} (hM : 0 ≤ M) {q : X} {f : ℝ → X → ℂ}
    (hf : ∀ᶠ r : ℝ in 𝓝[>] 0, ContMDiff Iᵣ IC ∞ (f r) ∧
      (∀ z, dist q z < 4*r → D.laplacian (fun y => (f r y).re) z = 0 ∧
        D.laplacian (fun y => (f r y).im) z = 0) ∧
      (∫ z in ball q (4*r), ‖f r z‖^2 ∂g.volumeMeasure) ≤ M * r^(2*(n+2))) :
    Tendsto (fun r => f r q) (𝓝[>] 0) (𝓝 0) ∧
      ∀ v, Tendsto (fun r => mvfderiv Iᵣ (f r) q v) (𝓝[>] 0) (𝓝 0) := by
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨C,_,hb⟩ := jet_bound D hm hn hc hd hric ha hvol hM
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖f r q‖ ≤ 2*C*r^2 ∧
      ∀ v, ‖mvfderiv Iᵣ (f r) q v‖ ≤ (2*ChengYau.C m*C*g.tangentNorm q v) * r := by
    filter_upwards [self_mem_nhdsWithin,hf] with r hr h
    change 0 < r at hr
    obtain ⟨h₀,hΔ,hint⟩ := h
    obtain ⟨hu,hv⟩ := smooth_parts h₀
    have bounds (u : X → ℝ) (h : ContMDiff Iᵣ R ∞ u)
        (habs : ∀ z, |u z| ≤ ‖f r z‖) :
        (∫ z in ball q (4*r), (u z)^2 ∂g.volumeMeasure) ≤ M * r^(2*(n+2)) := by
      apply le_trans _ hint
      refine setIntegral_mono_on (integral_on_ball (h.continuous.pow 2) _ _)
        (integral_on_ball (h₀.continuous.norm.pow 2) _ _) measurableSet_ball (fun z _ => ?_)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (habs z) 2
    have h₁ := hb _ q r hr hu (fun z hz => (hΔ z hz).1)
      (bounds _ hu (fun z => Complex.abs_re_le_norm _))
    have h₂ := hb _ q r hr hv (fun z hz => (hΔ z hz).2)
      (bounds _ hv (fun z => Complex.abs_im_le_norm _))
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_,fun v => ?_⟩
    · linarith only [h₁.1,h₂.1]
    · apply (Complex.norm_le_abs_re_add_abs_im _).trans
      change |Complex.reCLM (mvfderiv Iᵣ (f r) q v)| + |Complex.imCLM (mvfderiv Iᵣ (f r) q v)| ≤ _
      rw [← mvfderiv_linear (h₀ q) Complex.reCLM,← mvfderiv_linear (h₀ q) Complex.imCLM]
      exact (add_le_add (h₁.2 v) (h₂.2 v)).trans_eq (by ring)
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · apply squeeze_zero_norm' (hs.mono fun _ h => h.1)
    simpa using (tendsto_const_nhds (x := 2*C)).mul (ht.pow 2)
  · intro v
    apply squeeze_zero_norm' (hs.mono fun _ h => h.2 v)
    simpa using (tendsto_const_nhds (x := 2*ChengYau.C m*C*g.tangentNorm q v)).mul ht

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
