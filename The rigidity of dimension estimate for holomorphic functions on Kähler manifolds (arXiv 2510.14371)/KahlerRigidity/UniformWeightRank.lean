import KahlerRigidity.UniformWeight
import KahlerRigidity.CheegerColding.ProperCoordinates
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Real regularity on a dense open set

The atlas hypothesis guarantees smoothness of the forward complex
charts in the real structure. No assumption about smooth inverse
charts is needed. A real Sard argument in the image of a holomorphic
inverse branch supplies points of full real rank.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

open KahlerRigidity.CheegerColding MeasureTheory

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 m
local notation "E" => Fin n → ℂ

local notation "H" => EuclideanSpace ℝ (Fin m)

def Nondegenerate (m : ℕ) {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    (F : X → E) (x : X) : Prop :=
  ∀ v : TangentSpace (𝓡 m) x, v ≠ 0 → column F x v ≠ 0

theorem column_eq {F : X → E} (hF : HolomorphicTuple K F) (x : X)
    (v : TangentSpace Iᵣ x) : column F x v = mvfderiv Iᵣ F x v := by
  have h : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ F := contMDiff_pi_space.mpr fun j => (hF j).1
  funext j
  let P : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj j
  change mvfderiv Iᵣ (P ∘ F) x v = P (mvfderiv Iᵣ F x v)
  have hP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) P (F x) := P.differentiableAt.mdifferentiableAt
  unfold mvfderiv
  rw [mfderiv_comp _ hP ((h x).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

private theorem source_rank {F : X → E} (hF : HolomorphicTuple K F)
    (L : E ≃L[ℝ] H) (p : X) {z : H}
    (hz : z ∈ (chartAt H p).target)
    (hdet : (fderiv ℝ (L ∘ F ∘ (chartAt H p).symm) z).det ≠ 0) :
    Nondegenerate m F ((chartAt H p).symm z) := by
  let c := chartAt H p
  let A := fderiv ℝ (L ∘ F ∘ c.symm) z
  have hinj : Function.Injective A.toLinearMap := by
    by_contra hn
    apply hdet
    change LinearMap.det A.toLinearMap = 0
    rwa [LinearMap.det_eq_zero_iff_ker_ne_bot,ne_eq,LinearMap.ker_eq_bot]
  have hsur : Function.Surjective A := (LinearMap.injective_iff_surjective).mp hinj
  have hc := mdifferentiableAt_atlas_symm (I := Iᵣ) (e := c) (chart_mem_atlas _ _) hz
  have hf : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ F := contMDiff_pi_space.mpr fun j => (hF j).1
  have hf' := (hf (c.symm z)).mdifferentiableAt (by simp)
  have he : ∀ w : H, A w = L (mvfderiv Iᵣ F (c.symm z) (mfderiv Iᵣ Iᵣ c.symm z w)) := by
    intro w
    unfold A
    rw [← mfderiv_eq_fderiv,mfderiv_comp _ L.differentiableAt.mdifferentiableAt
      (hf'.comp z hc),mfderiv_comp _ hf' hc]
    simp only [mfderiv_eq_fderiv,
      ContinuousLinearEquiv.fderiv]
    rfl
  let B := mvfderiv Iᵣ F (c.symm z)
  have hb : Function.Surjective B.toLinearMap := by
    intro b
    obtain ⟨w,hw⟩ := hsur (L b)
    exact ⟨mfderiv Iᵣ Iᵣ c.symm z w,L.injective ((he w).symm.trans hw)⟩
  have hdim : Module.finrank ℝ (TangentSpace Iᵣ (c.symm z)) = Module.finrank ℝ E :=
    L.symm.toLinearEquiv.finrank_eq
  let _ : FiniteDimensional ℝ (TangentSpace Iᵣ (c.symm z)) := inferInstanceAs (FiniteDimensional ℝ H)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hb
  intro v hv h
  rw [column_eq K hF] at h
  exact hv (hi (h.trans (map_zero B).symm))

theorem nondegenerate_near_branch {F : X → E} (hF : HolomorphicTuple K F)
    (hdim : m = 2*n) (U : OpenPartialHomeomorph X E) (he : EqOn F U U.source)
    {V : Set X} (hV : IsOpen V) {p : X} (hp : p ∈ V) (hp' : p ∈ U.source) :
    ∃ x ∈ V ∩ U.source, ∀ᶠ y in 𝓝 x, Nondegenerate m F y := by
  let c := chartAt H p
  let L : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace,Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,hdim,mul_comm])
  let G := L ∘ F ∘ c.symm
  let A := (V ∩ U.source) ∩ c.source
  have hA : IsOpen A := (hV.inter U.open_source).inter c.open_source
  have hne : A.Nonempty := ⟨p,⟨hp,hp'⟩,mem_chart_source _ _⟩
  have hu := U.isOpen_image_of_subset_source hA (show A ⊆ U.source from fun _ h => h.1.2)
  have hm : volume (G '' (c '' A)) ≠ 0 := by
    have ho := L.toHomeomorph.isOpenMap _ hu
    refine (lt_of_lt_of_le (ho.measure_pos volume ((hne.image U).image L)) (measure_mono ?_)).ne'
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨c x,⟨x,hx,rfl⟩,?_⟩
    change L (F (c.symm (c x))) = L (U x)
    rw [c.left_inv hx.2,he hx.1.2]
  have hh : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ F := contMDiff_pi_space.mpr fun j => (hF j).1
  have hG (z) (hz : z ∈ c.target) : ContDiffAt ℝ ∞ G z := by
    have hc : ContMDiffOn Iᵣ Iᵣ ∞ c.symm c.target := contMDiffOn_chart_symm
    exact (L.contDiff.contMDiff.contMDiffAt.comp z
      ((hh _).comp z (hc.contMDiffAt (c.open_target.mem_nhds hz)))).contDiffAt
  obtain ⟨z,hz,hd⟩ : ∃ z ∈ c '' A, (fderiv ℝ G z).det ≠ 0 := by
    by_contra! hn
    apply hm
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ G) volume _ hn
    rintro _ ⟨x,hx,rfl⟩
    exact ((hG _ (c.map_source hx.2)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨x,hx,rfl⟩ := hz
  have hd' : ContinuousAt (fun z => (fderiv ℝ G z).det) (c x) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hG _ (c.map_source hx.2)).continuousAt_fderiv (by simp))
  refine ⟨x,hx.1,?_⟩
  filter_upwards [c.open_source.mem_nhds hx.2,
    (c.continuousAt hx.2).eventually (hd'.eventually_ne hd)] with y hy hy'
  have h := source_rank K hF L p (c.map_source hy) hy'
  simpa only [show (chartAt H p).symm (c y) = y from c.left_inv hy] using h

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem dense_nondegenerate {F : X → E} (hF : HolomorphicTuple K F)
    (hdim : m = 2*n) (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F)
    (hreg : Dense (HolomorphicImage.regular F)) :
    Dense (HolomorphicImage.regular F ∩ interior {x | Nondegenerate m F x}) := by
  rw [dense_iff_inter_open]
  intro V hV hne
  obtain ⟨p,hp',hp⟩ := hreg.exists_mem_open hV hne
  obtain ⟨U,hu,he,_⟩ := inverse_branch_of_regular hf hp'
  obtain ⟨x,⟨⟨hv,hr⟩,_⟩,hx⟩ := nondegenerate_near_branch K hF hdim U he
    (hV.inter (HolomorphicImage.regular_open hf)) ⟨hp,hp'⟩ hu
  exact ⟨x,hv,hr,mem_interior_iff_mem_nhds.mpr hx⟩

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
