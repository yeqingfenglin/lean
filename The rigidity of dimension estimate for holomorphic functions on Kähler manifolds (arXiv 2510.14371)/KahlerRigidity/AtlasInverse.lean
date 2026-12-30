import KahlerRigidity.AtlasInverseLimit
import KahlerRigidity.LiuAtlas

/-!
# From the real Cauchy–Riemann equation to the complex atlas

A real-smooth scalar function with complex-linear differential is
holomorphic in the compatible atlas. The proof uses signed convolution
in real coordinates and does not assume that the holomorphic coordinate
charts have invertible real differentials.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Function PoincareMT
open scoped Manifold Topology ContDiff

namespace KahlerRigidity.Liu.ParallelComplexStructure

open KahlerRigidity.AtlasInverse

variable {m n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {f : X → ℂ} {U : Set X}

omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
private theorem pullback_cr
    {R : OpenPartialHomeomorph (Fin n → ℂ) X} {x : Fin n → ℂ}
    (hR : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) ∞ R x)
    (hs : ContMDiffAt (𝓡 (m+1)) 𝓘(ℝ, ℂ) ∞ f (R x))
    (hJ : ∀ v, mvfderiv (𝓡 (m+1)) f (R x) (K.J (R x) v) =
      Complex.I * mvfderiv (𝓡 (m+1)) f (R x) v)
    (u w : Fin n → ℂ)
    (hw : mfderiv 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) R x w =
      K.J (R x) (mfderiv 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) R x u)) :
    fderiv ℝ (f ∘ R) x w = Complex.I * fderiv ℝ (f ∘ R) x u := by
  have hd (v : Fin n → ℂ) : fderiv ℝ (f ∘ R) x v =
      mvfderiv (𝓡 (m+1)) f (R x) (mfderiv 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) R x v) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp))]
    rfl
  rw [hd,hd,hw,hJ]

private theorem compatible_pair
    (ha : K.AtlasCompatible n) (hU : IsOpen U)
    (hs : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℂ) ∞ f U)
    (hJ : ∀ y ∈ U, ∀ v, mvfderiv (𝓡 (m+1)) f y (K.J y v) =
      Complex.I * mvfderiv (𝓡 (m+1)) f y v)
    {R : OpenPartialHomeomorph (Fin n → ℂ) X}
    (hR : ∀ x ∈ R.source, ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) ∞ R x)
    (hD : R.MDifferentiable 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)))
    {c : OpenPartialHomeomorph X (Fin n → ℂ)} (hc : c ∈ atlas (Fin n → ℂ) X) :
    RealPair (R.trans (c.restrOpen U hU)) (f ∘ R) := by
  let e := R.trans (c.restrOpen U hU)
  have hsrc {x : Fin n → ℂ} (hx : x ∈ e.source) :
      x ∈ R.source ∧ R x ∈ c.source ∧ R x ∈ U := hx
  have hcoord (i : Fin n) :
      ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℂ) ∞ (fun y => c y i) c.source ∧
      ∀ y ∈ c.source, ∀ v, mvfderiv (𝓡 (m+1)) (fun z => c z i) y (K.J y v) =
        Complex.I * mvfderiv (𝓡 (m+1)) (fun z => c z i) y v := by
    apply K.smooth_and_linear_on ha c.open_source
    intro y hy
    let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (L.differentiableAt.mdifferentiableAt.comp y
      (mdifferentiableAt_atlas (I:=𝓘(ℂ, Fin n → ℂ)) hc hy)).mdifferentiableWithinAt
  have hchart (x) (hx : x ∈ e.source) : ContDiffAt ℝ ∞ e x := by
    apply contDiffAt_pi.mpr
    intro i
    exact (((hcoord i).1.contMDiffAt (c.open_source.mem_nhds (hsrc hx).2.1)).comp x
      (hR x (hsrc hx).1)).contDiffAt
  refine ⟨hchart, ?_, ?_⟩
  · intro x hx
    exact ((hs.contMDiffAt (hU.mem_nhds (hsrc hx).2.2)).comp x
      (hR x (hsrc hx).1)).contDiffAt
  intro x hx u
  obtain ⟨hxR,hxc,hxU⟩ := hsrc hx
  obtain ⟨w,hw⟩ := hD.mfderiv_surjective hxR
    (K.J (R x) (mfderiv 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) R x u))
  refine ⟨w,?_, K.pullback_cr (hR x hxR) (hs.contMDiffAt (hU.mem_nhds hxU))
    (hJ (R x) hxU) u w hw⟩
  funext i
  have h := K.pullback_cr (hR x hxR)
    ((hcoord i).1.contMDiffAt (c.open_source.mem_nhds hxc))
    ((hcoord i).2 (R x) hxc) u w hw
  change fderiv ℝ (fun y => e y i) x w = Complex.I * fderiv ℝ (fun y => e y i) x u at h
  rw [fderiv_apply ((hchart x hx).differentiableAt (by simp))] at h
  exact h

/-- The Cauchy–Riemann equation for the given parallel complex structure
implies holomorphicity on every open subset of the compatible atlas. -/
theorem holomorphic_of_smooth_and_linear_on
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n) (hU : IsOpen U)
    (hs : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℂ) ∞ f U)
    (hJ : ∀ y ∈ U, ∀ v, mvfderiv (𝓡 (m+1)) f y (K.J y v) =
      Complex.I * mvfderiv (𝓡 (m+1)) f y v) :
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f U := by
  intro p hp
  have hdim' : Module.finrank ℝ (Fin n → ℂ) = m+1 := by
    rw [hdim]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  let b := Module.finBasisOfFinrankEq ℝ (Fin n → ℂ) hdim'
  let L : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m+1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim')
  let A := L.toHomeomorph.toOpenPartialHomeomorph
  let d := chartAt (EuclideanSpace ℝ (Fin (m+1))) p
  let R := A.trans d.symm
  let c := chartAt (Fin n → ℂ) p
  let e := R.trans (c.restrOpen U hU)
  have hA : A.MDifferentiable 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) :=
    ⟨(L.differentiable.mdifferentiable).mdifferentiableOn,
      (L.symm.differentiable.mdifferentiable).mdifferentiableOn⟩
  have hD : R.MDifferentiable 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) :=
    hA.trans (mdifferentiable_chart (I:=𝓡 (m+1)) p).symm
  have hR (x) (hx : x ∈ R.source) :
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓡 (m+1)) ∞ R x := by
    have hdx : L x ∈ d.target := hx.2
    have hdc : ContMDiffAt (𝓡 (m+1)) (𝓡 (m+1)) ∞ d.symm (L x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hdx
    exact hdc.comp x (L.contDiff.contDiffAt.contMDiffAt)
  have hp' : p ∈ c.source := mem_chart_source _ _
  have hRp : p ∈ R.target := ⟨mem_chart_source _ _,mem_univ _⟩
  have he : c p ∈ e.target := by
    refine ⟨⟨c.map_source hp',?_⟩,?_⟩
    · change c.symm (c p) ∈ U
      rwa [c.left_inv hp']
    change c.symm (c p) ∈ R.target
    rwa [c.left_inv hp']
  have hh : DifferentiableAt ℂ ((f ∘ R) ∘ e.symm) (c p) :=
    (K.compatible_pair ha hU hs hJ hR hD (chart_mem_atlas _ p)).differentiableAt b he
  have hcm := mdifferentiableAt_atlas (I:=𝓘(ℂ, Fin n → ℂ)) (e:=c)
    (chart_mem_atlas _ p) hp'
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply (hh.mdifferentiableAt.comp p hcm).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp', R.open_target.mem_nhds hRp] with y hy hy'
  change f y = f (R (R.symm (c.symm (c y))))
  rw [c.left_inv hy, R.right_inv hy']

/-- Global converse to the smoothness and complex linearity of the
differential of a holomorphic function. -/
theorem holomorphic_of_smooth_and_linear
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hs : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℂ) ∞ f)
    (hJ : ∀ y v, mvfderiv (𝓡 (m+1)) f y (K.J y v) =
      Complex.I * mvfderiv (𝓡 (m+1)) f y v) :
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) f :=
  mdifferentiableOn_univ.mp (K.holomorphic_of_smooth_and_linear_on ha hdim
    isOpen_univ hs.contMDiffOn (fun y _ => hJ y))

end KahlerRigidity.Liu.ParallelComplexStructure
