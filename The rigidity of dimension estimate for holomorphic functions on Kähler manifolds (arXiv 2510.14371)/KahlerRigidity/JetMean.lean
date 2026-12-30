import KahlerRigidity.ChengYauMetric
import KahlerRigidity.UniformWeightMean

/-!
# From a local L² error to control of first jets

A datum holomorphic only near the interpolation points requires
the local form of the mean value and gradient estimates.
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
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)

theorem interior_harmonic (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hric : ∀ x v, 0 ≤ D.ricci x v v)
    {f : X → ℝ} (hf : ContMDiff Iᵣ R ∞ f) {q : X} {r : ℝ}
    (hΔ : ∀ z, dist q z < r → D.laplacian f z = 0) :
    InteriorEstimate (ChengYau.realConstant m) (fun z => (f z : ℂ)) q r := by
  intro p s M hs hM hp hb x y hx hy
  have h (z : X) (hz : dist p z < 2*s) := hΔ z (by linarith only [dist_triangle q p z,hz,hp])
  simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using
    ChengYau.abs_sub_le_on D hm hc hd hric hf h hs hM
      (fun z hz => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb z hz) hx hy

omit [ConnectedSpace X] in
theorem abs_mvfderiv_le (D : LeviCivitaData g) (f : X → ℝ)
    (x : X) (v : TangentSpace Iᵣ x) :
    |mvfderiv Iᵣ f x v| ≤ g.tangentNorm x (D.gradient f x) * g.tangentNorm x v := by
  rw [← D.inner_gradient]
  let _ : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
  have h := abs_real_inner_le_norm (D.gradient f x) v
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner] at h
  exact h

variable [MeasurableSpace X] [BorelSpace X]

theorem jet_bound [ProperSpace X] (D : LeviCivitaData g)
    (hm : 0 < m) (hn : 0 < n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hric : ∀ x v, 0 ≤ D.ricci x v v)
    {a : ℝ} (ha : 0 < a)
    (hvol : ∀ (x : X) (r : ℝ), 0 < r → a*r^(2*n) ≤ g.volumeMeasure.real (ball x r))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → ℝ) (q : X) (r : ℝ), 0 < r →
      ContMDiff Iᵣ R ∞ f → (∀ z, dist q z < 4*r → D.laplacian f z = 0) →
      (∫ z in ball q (4*r), (f z)^2 ∂g.volumeMeasure) ≤ M * r^(2*(n+2)) →
      |f q| ≤ C*r^2 ∧ ∀ v, |mvfderiv Iᵣ f q v| ≤
        (ChengYau.C m * C * g.tangentNorm q v) * r := by
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨B,hB,hb⟩ := mean_bound_on (ChengYau.realConstant_pos m) hn ha hvol
  let C := Real.sqrt (B * M) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun f q r hr hf hΔ hm₀ => ?_⟩
  have hsub (y : X) (hy : dist q y ≤ 2*r) : ∀ z, dist y z < r → dist q z < 4*r :=
    fun z hz => by linarith only [hy,hz,hr,dist_triangle q y z]
  have hsup (y : X) (hy : dist q y ≤ 2*r) : |f y| ≤ C*r^2 := by
    have h := hb (fun z => (f z : ℂ)) (Complex.continuous_ofReal.comp hf.continuous) y r hr
      (interior_harmonic D hm hc hd hric hf fun z hz => hΔ z (hsub y hy z hz))
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    have hsub' : ball y r ⊆ ball q (4*r) := by
      intro z hz
      rw [mem_ball,dist_comm] at hz ⊢
      exact hsub y hy z hz
    have hi := integral_on_ball (μ := g.volumeMeasure) (hf.continuous.pow 2) q (4*r)
    have hl : (∫ z in ball y r, (f z)^2 ∂g.volumeMeasure) ≤ M * r^(2*(n+2)) :=
      (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ hz => hsub' hz)).trans hm₀
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show Real.sqrt (B*M) ≤ C by unfold C; linarith) (sq_nonneg r))
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos hr (2*n))
    refine (h.trans (mul_le_mul_of_nonneg_left hl hB.le)).trans_eq ?_
    rw [mul_add,pow_add]
    ring
  refine ⟨hsup q (by rw [dist_self]; positivity),fun v => ?_⟩
  have hg := ChengYau.gradient_le_of_abs_le D hm hc hric (p := q) hr
    (by positivity : 0 < C*r^2) hf.contMDiffOn
    (fun z hz => hΔ z (by rw [← hd] at hz; linarith))
    (fun z hz => hsup z (by rw [← hd] at hz; exact hz.le))
    (x := q) (by rw [← hd,dist_self]; exact hr.le)
  refine ((abs_mvfderiv_le D f q v).trans (mul_le_mul_of_nonneg_right hg
    (show 0 ≤ g.tangentNorm q v from Real.sqrt_nonneg _))).trans_eq ?_
  field_simp

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
