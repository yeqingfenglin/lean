import Applications.MixedLimitGradient
import Applications.MixedLimitAlignment
import KahlerRigidity.MixedLimitSlices

/-!
# The Cauchy–Riemann system on the Euclidean limit

The subsequence and the complex directions are fixed before choosing
the holomorphic functions.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

section Holomorphic

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {x p : X} {u v f h : X → ℝ} {δ : ℝ}

local notation "Iᵣ" => 𝓡 (m+1)


omit [IsManifold (𝓡 (m+1)) ∞ X] in
private theorem projected_derivative {f : X → ℂ} (hf : ContMDiffAt Iᵣ 𝓘(ℝ, ℂ) ∞ f x)
    (P : ℂ →L[ℝ] ℝ) (w : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ (P ∘ f) x w = P (mvfderiv Iᵣ f x w) := by
  rw [mvfderiv_comp x P.differentiableAt.mdifferentiableAt
    (hf.mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

def SourceHolomorphic (f : X → ℂ) : Prop :=
  ContMDiff Iᵣ 𝓘(ℝ,ℂ) ∞ f ∧
    ∀ y w, mvfderiv Iᵣ f y (K.J y w) = Complex.I * mvfderiv Iᵣ f y w

theorem source_laplacians {f : X → ℂ} (hf : SourceHolomorphic K f) (y : X) :
    D.laplacian (Complex.reCLM ∘ f) y = 0 ∧ D.laplacian (Complex.imCLM ∘ f) y = 0 :=
  K.laplacian_pair (ParallelComplexStructure.smooth_parts hf.1).1
    (ParallelComplexStructure.smooth_parts hf.1).2 (K.isCR_of_mvfderiv hf.1 hf.2) y

end Holomorphic

variable {m n k : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ
variable {L : PointedLimit (0 : EuclideanSpace ℝ (Fin k)) X p} (A : L.BorelInverse)
    (M : ∀ i, RicciModel m 0 (X i))
    (J : ∀ i, letI := (M i).charts
              letI := (M i).smooth
              ParallelComplexStructure (M i).D)

variable {ε : ℕ → ℝ} {u : ∀ i, Fin k → X i → ℝ} {C : ℕ → Fin k → Fin k → ℝ}
    {x : EuclideanSpace ℝ (Fin k)} {y : ∀ i, X i}
    {f : ∀ i, X i → ℂ} {F : EuclideanSpace ℝ (Fin k) → ℂ} {B : EuclideanSpace ℝ (Fin k) →L[ℝ] ℂ}

omit [∀ i, BorelSpace (X i)] in
theorem complex_derivative_tendsto (hm : 0 < m) (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ i in atTop, letI := (M i).charts
                         letI := (M i).smooth
                         Frame (J i) (p i) (A.pull i) (ε i) (u i) (C i))
    (hx : x ∈ ball (0 : E) (1/2))
    (hy : ∀ᶠ i in atTop, y i ∈ ball (p i) 1 ∧ dist (y i) (L.sample i x) ≤ ε i)
    (hF : HasFDerivAt F B x) (hf : UniformApprox p A.pull f F)
    (hs : ∀ i, letI := (M i).charts
               letI := (M i).smooth
               SourceHolomorphic (J i) (f i))
    (w : ∀ i, letI := (M i).charts
              TangentSpace (𝓡 (m+1)) (y i))
    (hw : ∀ᶠ i in atTop, letI := (M i).charts
                         letI := (M i).smooth
                         (M i).g.tangentNorm (y i) (w i) ≤ harmonicLip m) :
    Tendsto (fun i => letI := (M i).charts
                      letI := (M i).smooth
                      mvfderiv (𝓡 (m+1)) (f i) (y i) (w i) -
                        ∑ j, (M i).g.inner (y i) (w i) ((M i).D.gradient (u i j) (y i)) • B (e j))
      atTop (𝓝 0) := by
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  let d (i : ℕ) := mvfderiv (𝓡 (m+1)) (f i) (y i) (w i) -
    ∑ j, (M i).g.inner (y i) (w i) ((M i).D.gradient (u i j) (y i)) • B (e j)
  have ht (P : ℂ →L[ℝ] ℝ) (hp : ∀ z : ℂ, ‖P z‖ ≤ ‖z‖)
      (hl : ∀ i z, (M i).D.laplacian (P ∘ f i) z = 0) :
      Tendsto (fun i => P (d i)) atTop (𝓝 0) := by
    have hpf : UniformApprox p A.pull (fun i => P ∘ f i) (P ∘ F) := by
      intro η hη
      filter_upwards [hf η hη] with i hi
      intro z hz
      simp only [Function.comp_apply,dist_eq_norm,← map_sub]
      exact (hp (f i z - F (A.pull i z))).trans (by simpa only [dist_eq_norm] using hi z hz)
    have hps (i) : ContMDiff (𝓡 (m+1)) 𝓘(ℝ,ℝ) ∞ (P ∘ f i) :=
      P.contDiff.contMDiff.comp (hs i).1
    have h := derivative_tendsto A M J hm (ε := ε) (u := u) (C := C)
      (x := x) (y := y) (f := fun i => P ∘ f i) (F := P ∘ F) (B := P.comp B)
      he hu hx hy (P.hasFDerivAt.comp x hF) hpf
      (fun i => ⟨hps i,hl i⟩) w hw
    refine h.congr' (Eventually.of_forall fun i => ?_)
    unfold d
    rw [projected_derivative ((hs i).1 (y i))]
    simp only [map_sub,map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply]
  have hr := ht Complex.reCLM (fun z => by
    simpa only [Real.norm_eq_abs, Complex.reCLM_apply] using Complex.abs_re_le_norm z)
    (fun i z => (source_laplacians (J i) (hs i) z).1)
  have hi := ht Complex.imCLM (fun z => by
    simpa only [Real.norm_eq_abs, Complex.imCLM_apply] using Complex.abs_im_le_norm z)
    (fun i z => (source_laplacians (J i) (hs i) z).2)
  have h := (tendsto_ofReal_iff.mpr hr).add ((tendsto_ofReal_iff.mpr hi).mul_const Complex.I)
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im,Complex.ofReal_zero,
    zero_mul,add_zero] using h

/-- The same compression works for every polynomial limit, including
limits obtained from unrelated sequences of functions. -/
theorem polynomial_compression (hm : 0 < m) (hdim : m+1 = 2*n) :
    ∃ S : E →ₗᵢ[ℝ] H, ∀ (P : MvPolynomial (Fin k) ℂ) (f : ∀ i, X i → ℂ),
      (∀ i, letI := (M i).charts
            letI := (M i).smooth
            SourceHolomorphic (J i) (f i)) →
      UniformApprox p A.pull f (fun z => realEval z P) → LocalCR S P := by
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  obtain ⟨ε,u,C,φ,S,he,hε,hu,hφ,hS⟩ := common_sequence A M J hm hdim
  refine ⟨S,fun P f hs hf => ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0:ℝ) < 1/2)] with x hx
  have hbase : ∀ᶠ i in atTop, L.sample i x ∈ ball (p i) (1/2) := by
    filter_upwards [(L.dist_tendsto x 0).eventually (gt_mem_nhds (mem_ball.mp hx))] with i hi
    rw [mem_ball,← L.base i]
    exact hi
  obtain ⟨y,hy⟩ := choose_eventually p ((hu.and hbase).mono fun i hi =>
    Frame.sample hi.1 _ hi.2)
  have hy' : ∀ᶠ i in atTop, y i ∈ ball (p i) 1 ∧ dist (y i) (L.sample i x) ≤ ε i := by
    filter_upwards [hy,hbase] with i hi hb
    refine ⟨mem_ball.mpr ?_,(mem_ball.mp hi.1).le⟩
    linarith [mem_ball.mp hi.1,mem_ball.mp hb,dist_triangle (y i) (L.sample i x) (p i),(hε i).2]
  let V (i) (a) := (M i).D.gradient (u i a) (y i)
  let W (i) (a) := (J i).J (y i) (V i a)
  let G (i) (a b) := (M i).g.inner (y i) (V i a) (V i b)
  let R (i) (a b) := (M i).g.inner (y i) (W i a) (V i b)
  let D (i) (a) := mvfderiv (𝓡 (m+1)) (f i) (y i) (V i a)
  let F := fun z : E => realEval z P
  have hd : HasFDerivAt F (fderiv ℝ F x) x :=
    (analytic_realEval P _ (mem_univ x)).differentiableAt.hasFDerivAt
  have hV (a) : ∀ᶠ i in atTop, (M i).g.tangentNorm (y i) (V i a) ≤ harmonicLip m := by
    filter_upwards [hu,hy'] with i hi hi'
    exact hi.lip a _ (ball_subset_ball (show (1:ℝ) ≤ 10 by norm_num) hi'.1)
  have hW (a) : ∀ᶠ i in atTop, (M i).g.tangentNorm (y i) (W i a) ≤ harmonicLip m := by
    filter_upwards [hV a] with i hi
    exact (rotated_norm (J i) _ _).le.trans hi
  have lim (w : ∀ i, TangentSpace (𝓡 (m+1)) (y i))
      (hw : ∀ᶠ i in atTop, (M i).g.tangentNorm (y i) (w i) ≤ harmonicLip m) :
      Tendsto (fun i => mvfderiv (𝓡 (m+1)) (f i) (y i) (w i) -
        ∑ j, (M i).g.inner (y i) (w i) (V i j) • fderiv ℝ F x (e j)) atTop (𝓝 0) :=
    complex_derivative_tendsto A M J hm (ε := ε) (u := u) (C := C)
      (x := x) (y := y) (f := f) (F := F) (B := fderiv ℝ F x)
      he hu hx hy' hd hf hs w hw
  apply cr_of_limits S (fderiv ℝ F x) (G ∘ φ) (R ∘ φ) (D ∘ φ)
  · intro a b
    exact tendsto_error tendsto_const_nhds (he.comp hφ.tendsto_atTop)
      ((hφ.tendsto_atTop.eventually hy).mono fun i hi => (hi.2 a b).1)
  · intro a b
    exact tendsto_error (hS a b) (he.comp hφ.tendsto_atTop)
      ((hφ.tendsto_atTop.eventually hy).mono fun i hi => (hi.2 a b).2)
  · intro a
    exact (lim (fun i => V i a) (hV a)).comp hφ.tendsto_atTop
  · intro a
    have ht := (lim (fun i => W i a) (hW a)).comp hφ.tendsto_atTop
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    exact congrArg (fun z => z - ∑ b, R (φ i) a b • fderiv ℝ F x (e b))
      ((hs (φ i)).2 _ (V (φ i) a))

theorem common_mixed_coordinates (hm : 0 < m) (hdim : m+1 = 2*n)
    (hk : n+1 ≤ k) (hk' : k < 2*n) :
    ∃ T : SplitSpace (k-n) (2*n-k) ≃ₗᵢ[ℝ] E,
      ∀ (P : MvPolynomial (Fin k) ℂ) (f : ∀ i, X i → ℂ),
      (∀ i, letI := (M i).charts
            letI := (M i).smooth
            SourceHolomorphic (J i) (f i)) →
      UniformApprox p A.pull f (fun z => realEval z P) →
        EntireSlices T P ∧ HarmonicSlices T P := by
  obtain ⟨S,hS⟩ := polynomial_compression A M J hm hdim
  obtain ⟨T,hT⟩ := adapted_coordinates S hk hk'
  refine ⟨T,fun P f hs hf => ?_⟩
  have h := hS P f hs hf
  exact ⟨h.entire T hT,h.harmonic T hT⟩

end KahlerRigidity.CheegerColding.MixedLimit
