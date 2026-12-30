import KahlerRigidity.WeightedCaccioppoliTests
import KahlerRigidity.WeightedCaccioppoliError

/-!
# Weighted Caccioppoli inequality for a weak solution

The argument uses smooth approximations only after localizing. Their
mixed error goes to zero by the first-order energy estimate. Passing
to the completion leaves just the global weighted mass and the
gradient bound for the cutoff. The conclusion tests the
antiholomorphic derivative against arbitrary compact vector fields.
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


variable [PreconnectedSpace X]

theorem local_test_bound {φ χ : X → ℝ} {f : X → ℂ} {Z : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hχ : ContMDiff Iᵣ R ∞ χ) (hf : WeakEquationOn K Ω φ f)
    {F : X → ℝ} (hF : Integrable F g.volumeMeasure) (hn : ∀ z, 0 ≤ F z)
    (hcost : ∀ z ∈ tsupport χ, ‖f z‖^2 * g.inner z (D.gradient χ z) (D.gradient χ z) *
      Real.exp (-φ z) ≤ F z)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z)
    (hχZ : ∀ z ∈ tsupport Z, χ z = 1)
    {C A B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hw : ∀ x ∈ Ω, Real.exp (-φ x) ≤ C) (hsub : tsupport χ ⊆ Ω)
    (hd : ∀ z, g.inner z (D.gradient χ z) (D.gradient χ z) ≤ B)
    (hA : 0 ≤ A) (hm : ∀ a : EnergyTest D Ω, ‖a.mulSmooth χ hχ‖ ≤ A * ‖a‖)
    (u v : H1Zero D Ω) (hu : ∀ᵐ z ∂g.volumeMeasure, z ∈ tsupport χ →
      toL2 D Ω u z = (f z).re ∧ toL2 D Ω v z = (f z).im)
    (r s : H1Zero D Ω) :
    (weakPair K (fun _ => 0) Z r s)^2 ≤
      (Real.sqrt ((2*C*(‖r-u‖^2 + ‖s-v‖^2)) *
         (2*C*((A*(A*‖r‖))^2+(A*(A*‖s‖))^2))) +
       (2*B*C*(‖r-u‖^2 + ‖s-v‖^2) +
         2 * (∫ z, F z ∂g.volumeMeasure))) *
      form g (fun z => -φ z) Z Z := by
  have hz : ContMDiff Iᵣ R ∞ (fun _ : X => (0 : ℝ)) := contMDiff_const
  induction r,s using Completion.induction_on₂ with
  | hp =>
    exact isClosed_le ((weakPair_continuous K hz hZ cZ).pow 2) (by fun_prop)
  | ih a b =>
    let P := a.mulSmooth χ hχ
    let Q := b.mulSmooth χ hχ
    have heq : pairing K (fun _ => 0) Z a b = pairing K (fun _ => 0) Z P Q := by
      apply pairing_local K _ hZ
      refine Eventually.of_forall fun z h => ?_
      simp [P,Q,hχZ z h]
    have hp := dbar_smooth K P.smooth Q.smooth
    have cp := dbar_support K P.hasCompactSupport Q.hasCompactSupport
    rw [weakPair_coe,heq,pairing_form K hz P.smooth Q.smooth hZ cZ,Completion.norm_coe,
      Completion.norm_coe]
    have h := form_cauchy g hφ.continuous hz.continuous hp hZ cp cZ
    simp only [mul_zero,zero_sub] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (form_nonneg g _ _)
    exact (localized_energy K hφ hχ hC hB (fun z hz => hw z (hsub hz))
      hd hF hn hcost u v hu a b).trans
        (add_le_add (mixed_estimate K hφ hχ hf hC hw hA hm u v hu a b) le_rfl)

theorem local_caccioppoli {φ χ : X → ℝ} {f : X → ℂ} {Z : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hχ : ContMDiff Iᵣ R ∞ χ) (cχ : HasCompactSupport χ)
    (hf : WeakEquationOn K Ω φ f)
    {F : X → ℝ} (hF : Integrable F g.volumeMeasure) (hn : ∀ z, 0 ≤ F z)
    (hcost : ∀ z ∈ tsupport χ, ‖f z‖^2 * g.inner z (D.gradient χ z) (D.gradient χ z) *
      Real.exp (-φ z) ≤ F z)
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z)
    (hχZ : ∀ z ∈ tsupport Z, χ z = 1)
    {B : ℝ} (hB : 0 ≤ B) (hΩ : IsCompact (closure Ω)) (hsub : tsupport χ ⊆ Ω)
    (hd : ∀ z, g.inner z (D.gradient χ z) (D.gradient χ z) ≤ B)
    (u v : H1Zero D Ω) (hu : ∀ᵐ z ∂g.volumeMeasure, z ∈ tsupport χ →
      toL2 D Ω u z = (f z).re ∧ toL2 D Ω v z = (f z).im) :
    (pairing K (fun _ => 0) Z (fun z => (f z).re) (fun z => (f z).im))^2 ≤
      (2 * (∫ z, F z ∂g.volumeMeasure)) *
        form g (fun z => -φ z) Z Z := by
  obtain ⟨C,hC⟩ := hΩ.exists_bound_of_continuousOn hφ.continuous.neg.rexp.continuousOn
  have hw : ∀ x ∈ Ω, Real.exp (-φ x) ≤ |C| := fun x hx =>
    (le_abs_self _).trans ((hC _ (subset_closure hx)).trans (le_abs_self C))
  obtain ⟨A,hA,hm⟩ := exists_mulSmooth_norm_bound (D := D) (Ω := Ω) χ hχ cχ
  have h := local_test_bound K hφ hχ hf hF hn hcost hZ cZ hχZ (abs_nonneg C) hB hw hsub hd hA hm u v hu u v
  have he : weakPair K (fun _ => 0) Z u v =
      pairing K (fun _ => 0) Z (fun z => (f z).re) (fun z => (f z).im) := by
    apply pairing_local K _ hZ
    filter_upwards [hu] with z hz hz'
    exact hz (subset_tsupport χ (show χ z ≠ 0 by rw [hχZ z hz']; norm_num))
  rw [he] at h
  simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_add,mul_zero,zero_mul,Real.sqrt_zero] using h

theorem energy_lift (D : LeviCivitaData g) {f : X → ℂ}
    (hr : LocalEnergy D (fun x => (f x).re)) (hi : LocalEnergy D (fun x => (f x).im))
    {S : Set X} (hc : IsCompact S) :
    ∃ Ω : Set X, IsCompact (closure Ω) ∧ S ⊆ Ω ∧
      ∃ u v : H1Zero D Ω, ∀ᵐ z ∂g.volumeMeasure, z ∈ S →
        toL2 D Ω u z = (f z).re ∧ toL2 D Ω v z = (f z).im := by
  obtain ⟨P⟩ := g.nonempty_compactExhaustion
  let _ : SigmaCompactSpace X :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨P,P.isCompact,P.iUnion_eq⟩
  obtain ⟨N,hN⟩ := P.exists_superset_of_isCompact hc
  obtain ⟨χ,hzero,hone,-⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (n := ⊤) Iᵣ isOpen_interior.isClosed_compl (P.isCompact N).isClosed
    (disjoint_compl_left_iff.mpr (P.subset_interior_succ N))
  have hχ : tsupport (χ : X → ℝ) ⊆ P (N+1) := by
    refine closure_minimal ?_ (P.isCompact _).isClosed
    intro x hx
    by_contra hn
    exact hx (hzero (fun h => hn (interior_subset h)))
  let Ω := interior (P (N+1+1))
  have ho : IsOpen Ω := isOpen_interior
  have hΩ : IsCompact (closure Ω) := (P.isCompact _).of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset (P.isCompact _).isClosed)
  let η : EnergyTest D Ω := ⟨χ,χ.contMDiff,
    (P.isCompact _).of_isClosed_subset (isClosed_tsupport _) hχ,
    hχ.trans (P.subset_interior_succ (N+1))⟩
  obtain ⟨u,hu⟩ := hr Ω ho hΩ η
  obtain ⟨v,hv⟩ := hi Ω ho hΩ η
  refine ⟨Ω,hΩ,hN.trans ((P.subset_interior_succ N).trans
    (interior_subset.trans (P.subset_interior_succ (N+1)))),u,v,?_⟩
  filter_upwards [hu,hv] with z h h' hz
  have he : η z = 1 := hone (hN hz)
  simpa only [he,one_mul] using And.intro h h'

theorem caccioppoli {φ χ : X → ℝ} {f : X → ℂ} {Z : TM}
    (hφ : ContMDiff Iᵣ R ∞ φ) (hf : WeakSolution K φ f)
    (hr : LocalEnergy D (fun x => (f x).re)) (hi : LocalEnergy D (fun x => (f x).im))
    (hZ : ContMDiff Iᵣ IT ∞ (T% Z)) (cZ : HasCompactSupport Z)
    (hχ : ContMDiff Iᵣ R ∞ χ) (cχ : HasCompactSupport χ)
    (hχZ : ∀ z ∈ tsupport Z, χ z = 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ z, g.inner z (D.gradient χ z) (D.gradient χ z) ≤ B) :
    (pairing K (fun _ => 0) Z (fun z => (f z).re) (fun z => (f z).im))^2 ≤
      (2*B * (∫ z, ‖f z‖^2 * Real.exp (-φ z) ∂g.volumeMeasure)) *
        form g (fun z => -φ z) Z Z := by
  obtain ⟨Ω,hΩ,hs,u,v,hu⟩ := energy_lift D hr hi cχ.isCompact
  let F z := B * (‖f z‖^2 * Real.exp (-φ z))
  have hF : Integrable F g.volumeMeasure := hf.integrable.const_mul _
  have hcost (z) (_ : z ∈ tsupport χ) :
      ‖f z‖^2 * g.inner z (D.gradient χ z) (D.gradient χ z) * Real.exp (-φ z) ≤ F z := by
    unfold F
    rw [← mul_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd z) (sq_nonneg _)) (Real.exp_pos _).le
  have he : WeakEquationOn K Ω φ f :=
    fun a b ha hb ca cb _ _ => hf.equation a b ha hb ca cb
  have h := local_caccioppoli K hφ hχ cχ he hF (fun z => by unfold F; positivity)
    hcost hZ cZ hχZ hB hΩ hs hd u v hu
  unfold F at h
  rwa [integral_const_mul, ← mul_assoc 2 B] at h

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
