import KahlerRigidity.WeightedRepresentation
import PoincareLib.Geometry.Riemannian.Heat.Dirichlet.Spectrum.Basic
import PoincareLib.Geometry.Riemannian.Elliptic.Dirichlet.InteriorRegularity

/-!
# A dual test for membership in the local Dirichlet energy space

On a precompact open set, regular resolvent data contain a complete
orthonormal eigenbasis. A functional bounded in the energy of the
resolvent therefore has a representative in the energy completion.
No boundary regularity for the domain is needed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)

/-- Smooth representative of the resolvent and its classical equation
in the interior. Both equalities use the restricted volume measure. -/
def RegularData (D : LeviCivitaData g) (Ω : Set X)
    (f : Lp ℝ 2 (g.volumeMeasure.restrict Ω)) : Prop :=
  ∃ V : X → ℝ, ContMDiffOn Iᵣ R ∞ V Ω ∧
    V =ᵐ[g.volumeMeasure.restrict Ω] (toL2 D Ω (domainResolvent D Ω f) : X → ℝ) ∧
    (fun x => V x - D.laplacian V x) =ᵐ[g.volumeMeasure.restrict Ω] f

theorem RegularData.zero (D : LeviCivitaData g) (Ω : Set X) : RegularData D Ω 0 := by
  refine ⟨0,contMDiffOn_const,?_,?_⟩
  · rw [map_zero,map_zero]
    exact (Lp.coeFn_zero _ _ _).symm.filter_mono (ae_mono Measure.restrict_le_self)
  · filter_upwards [Lp.coeFn_zero ℝ 2 (g.volumeMeasure.restrict Ω)] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    have h : D.laplacian (fun _ => (0:ℝ)) x = 0 := by
      simpa using D.laplacian_const_mul 0 (fun _ => (0:ℝ)) x
    rw [hx]
    exact sub_eq_zero.mpr h.symm

theorem RegularData.smul {f : Lp ℝ 2 (g.volumeMeasure.restrict Ω)}
    (hf : RegularData D Ω f) (t : ℝ) : RegularData D Ω (t • f) := by
  obtain ⟨V,hV,he,hf'⟩ := hf
  refine ⟨fun x => t * V x,contMDiffOn_const.mul hV,?_,?_⟩
  · rw [map_smul,map_smul]
    filter_upwards [he, (Lp.coeFn_smul t (toL2 D Ω (domainResolvent D Ω f))).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx hx'
    rw [hx,hx']
    rfl
  · filter_upwards [hf',Lp.coeFn_smul t f] with x hx hx'
    change V x - D.laplacian V x = f x at hx
    rw [D.laplacian_const_mul,hx']
    change _ = t * f x
    rw [← hx,mul_sub]

omit [MeasurableSpace X] [BorelSpace X] in
theorem laplacian_add_on (D : LeviCivitaData g) (hΩ : IsOpen Ω)
    {U V : X → ℝ} (hU : ContMDiffOn Iᵣ R ∞ U Ω) (hV : ContMDiffOn Iᵣ R ∞ V Ω)
    {x : X} (hx : x ∈ Ω) :
    D.laplacian (fun y => U y + V y) x = D.laplacian U x + D.laplacian V x := by
  obtain ⟨u,hu,_,_,heu⟩ := exists_compact_smooth_germ hΩ hU hx
  obtain ⟨v,hv,_,_,hev⟩ := exists_compact_smooth_germ hΩ hV hx
  have he : (fun y => u y + v y) =ᶠ[𝓝 x] (fun y => U y + V y) := heu.add hev
  rw [← D.laplacian_eq_of_eventuallyEq he, D.laplacian_add hu hv,
    D.laplacian_eq_of_eventuallyEq heu, D.laplacian_eq_of_eventuallyEq hev]

theorem RegularData.add (hΩ : IsOpen Ω) {f h : Lp ℝ 2 (g.volumeMeasure.restrict Ω)}
    (hf : RegularData D Ω f) (hh : RegularData D Ω h) : RegularData D Ω (f + h) := by
  obtain ⟨U,hU,heu,hf'⟩ := hf
  obtain ⟨V,hV,hev,hh'⟩ := hh
  refine ⟨fun x => U x + V x,hU.add hV,?_,?_⟩
  · rw [map_add,map_add]
    filter_upwards [heu,hev,(Lp.coeFn_add (toL2 D Ω (domainResolvent D Ω f))
      (toL2 D Ω (domainResolvent D Ω h))).filter_mono (ae_mono Measure.restrict_le_self)] with x hu hv hs
    rw [hu,hv,hs]
    rfl
  · filter_upwards [hf',hh',Lp.coeFn_add f h,ae_restrict_mem hΩ.measurableSet] with x hu hv hs hx
    change U x - D.laplacian U x = f x at hu
    change V x - D.laplacian V x = h x at hv
    rw [laplacian_add_on D hΩ hU hV hx,hs]
    change _ = f x + h x
    rw [← hu,← hv]
    ring

theorem regularData_basis (D : LeviCivitaData g) (hn : 0 < m)
    (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω)) (i : EigenIndex D Ω) :
    RegularData D Ω (eigenbasis D Ω hn hΩ hc i) := by
  let v := energyEigenfunction D Ω hn hΩ hc i
  let f := eigenbasis D Ω hn hΩ hc i
  let c := i.1.1
  obtain ⟨V,hV,he,hΔ⟩ := exists_smooth_eigenfunction_representative D hn hΩ
    v (eigenvalue D Ω i) (energyEigenfunction_equation D Ω hn hΩ hc i)
  have hv : domainResolvent D Ω f = c • v := by
    change _ = c • c⁻¹ • domainResolvent D Ω f
    rw [smul_inv_smul₀ (show c ≠ 0 from i.1.2.1)]
  have hf : V =ᵐ[g.volumeMeasure.restrict Ω] f := by
    have ht : toDomainL2 D Ω v = f := toDomainL2_energyEigenfunction D Ω hn hΩ hc i
    exact he.trans (by rw [← ht]; exact (toDomainL2_ae v).symm)
  change RegularData D Ω f
  refine ⟨fun x => c * V x,contMDiffOn_const.mul hV,?_,?_⟩
  · rw [hv,map_smul]
    filter_upwards [he,(Lp.coeFn_smul c (toL2 D Ω v)).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hx hx'
    rw [hx,hx']
    rfl
  · filter_upwards [hf,ae_restrict_mem hΩ.measurableSet] with x hx hx'
    rw [D.laplacian_const_mul,← hx]
    calc
      _ = c * (1 + eigenvalue D Ω i) * V x := by
        rw [← mul_sub,sub_eq_add_neg,hΔ x hx']
        ring
      _ = V x := by rw [show c * (1 + eigenvalue D Ω i) = 1 from
          resolvent_eigenvalue_mul_one_add D Ω i,one_mul]

/-- A dual energy estimate against smooth resolvent tests gives a
first-order Sobolev representative. -/
theorem in_energy_of_resolvent_bound (hn : 0 < m) (hΩ : IsOpen Ω)
    (hc : IsCompact (closure Ω)) (u : Lp ℝ 2 (g.volumeMeasure.restrict Ω))
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ f, RegularData D Ω f →
      ⟪u,f⟫_ℝ^2 ≤ M * ‖domainResolvent D Ω f‖^2) :
    ∃ v : H1Zero D Ω, ‖v‖^2 ≤ M ∧ toDomainL2 D Ω v = u := by
  let P (x : H1Zero D Ω) (a : ℝ) := ∃ f, RegularData D Ω f ∧
    domainResolvent D Ω f = x ∧ ⟪u,f⟫_ℝ = a
  obtain ⟨v,hv,hrep⟩ := represent_tests P
    ⟨0,RegularData.zero D Ω,map_zero _,inner_zero_right _⟩ (by
      rintro _ _ _ _ ⟨f,hf,rfl,rfl⟩ ⟨h,hh,rfl,rfl⟩
      exact ⟨_,hf.add hΩ hh,map_add ..,inner_add_right ..⟩) (by
      rintro t _ _ ⟨f,hf,rfl,rfl⟩
      exact ⟨_,hf.smul t,map_smul ..,real_inner_smul_right ..⟩) hM (by
      rintro _ _ ⟨f,hf,rfl,rfl⟩
      exact hb f hf)
  refine ⟨v,hv,?_⟩
  apply (eigenbasis D Ω hn hΩ hc).repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← domainResolvent_inner,real_inner_comm,real_inner_comm u _]
  exact hrep _ _ ⟨_,regularData_basis D hn hΩ hc i,rfl,rfl⟩


end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
