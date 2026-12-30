import KahlerRigidity.FiniteFibersCutoff
import KahlerRigidity.FiniteFibersRegular

/-!
# Stokes' formula on a branch of quadratic growth coordinates

In complex dimension two the cofactor has norm equal to a single
gradient times the square root of the Jacobian. For quadratic growth
functions the gradient grows at most linearly. Finite volume and
finite area on the support therefore suffice to integrate by parts.
-/


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

open Set Filter MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m n : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {F : X → Fin n → ℂ}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 (m+1)) y
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "Iᵣ" => 𝓡 (m+1)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "E" => (Fin n → ℂ)
local notation "Idx" => (Fin n ⊕ Fin n)

open UniformWeight

variable {H : X → Fin 2 → ℂ}

def axis (i : Fin n ⊕ Fin n) : Fin n → ℂ :=
  Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j Complex.I) i

theorem column_axis (hf : HolomorphicTuple K H)
    (i : Fin 2 ⊕ Fin 2) (j : Fin 2) (hij : Sum.elim id id i ≠ j) (x : X) :
    column H x (pairCofactor D H i j x) = surfaceJac K H x • axis i := by
  cases i with
  | inl i => exact column_re_row K hf i j hij x
  | inr i => exact column_im_row K hf i j hij x

theorem pair_norm_surface (hf : HolomorphicTuple K H)
    (i : Fin 2 ⊕ Fin 2) (j : Fin 2) (hij : Sum.elim id id i ≠ j) (x : X) :
    g.tangentNorm x (pairCofactor D H i j x) =
      Real.sqrt (surfaceJac K H x) * g.tangentNorm x (frame D H (Sum.inl j) x) := by
  unfold RiemannianMetric.tangentNorm
  rw [pairCofactor_norm K hf]
  have h : pairDet K x (frame D H i x) (frame D H (Sum.inl j) x) = surfaceJac K H x := by
    cases i with
    | inl i => exact jac_eq_of_ne K i j hij x
    | inr i =>
      rw [← show K.J x (frame D H (Sum.inl i) x) = frame D H (Sum.inr i) x from
        congrFun (frame_rotate K hf i) x,pairDet_rotate]
      exact jac_eq_of_ne K i j hij x
  rw [h,Real.sqrt_mul (surfaceJac_nonneg K H x)]

variable [MeasurableSpace X] [BorelSpace X] [PreconnectedSpace X]

theorem surface_stokes {p : X} (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hr : ∀ z v, 0 ≤ D.ricci z v v)
    (hf : HolomorphicTuple K H) (he : ∀ j, HasGrowth p 2 (fun x => H x j))
    (i : Fin 2 ⊕ Fin 2) (j : Fin 2) (hij : Sum.elim id id i ≠ j)
    {s : Set X} (hs : g.volumeMeasure s < ⊤)
    (hJ : IntegrableOn (surfaceJac K H) s g.volumeMeasure)
    {u : X → ℝ} (hu : ContMDiff Iᵣ R ∞ u) (hsub : Function.support u ⊆ s)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    (hdu : Integrable (fun x => mvfderiv Iᵣ u x (pairCofactor D H i j x)) g.volumeMeasure) :
    (∫ x, mvfderiv Iᵣ u x (pairCofactor D H i j x) ∂g.volumeMeasure) = 0 := by
  apply unrestricted_piola D hc hd p _ (fun hv ht => pair_piola K hf i j hv ht) hu _ hdu
  have hM' : 0 ≤ M := (abs_nonneg _).trans (hM p)
  obtain ⟨C,hC,h⟩ := frame_growth K hm hc hd hr hf he (Sum.inl j)
  have hsupp : Function.support (fun x => |u x| *
      (g.tangentNorm x (pairCofactor D H i j x) / (1 + dist p x))) ⊆ s := by
    intro x hx
    exact hsub (show u x ≠ 0 from fun he' => hx (by simp [he']))
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) s g.volumeMeasure := integrableOn_const hs.ne
  have hb : IntegrableOn (fun x => M * ((1 + surfaceJac K H x) * C)) s g.volumeMeasure :=
    ((h1.add hJ).mul_const C).const_mul M
  simp_rw [pair_norm_surface K hf i j hij]
  have hv : ContMDiff Iᵣ R ∞
      (fun x => g.inner x (frame D H (Sum.inl j) x) (frame D H (Sum.inl j) x)) :=
    fun x => (inner_reg g (frame_smooth K hf x _) (frame_smooth K hf x _)).self_of_nhds
  refine Integrable.mono' hb ?_ (Eventually.of_forall fun x => ?_)
  · exact (hu.continuous.abs.mul ((((surfaceJac_smooth K hf).continuous.sqrt).mul
      hv.continuous.sqrt).div (continuous_const.add (continuous_const.dist continuous_id))
        (fun x => by change (1:ℝ) + dist p x ≠ 0; positivity))).aestronglyMeasurable
  · have hp : 0 ≤ g.tangentNorm x (frame D H (Sum.inl j) x) := Real.sqrt_nonneg _
    have hJ' := surfaceJac_nonneg K H x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_div_assoc]
    refine mul_le_mul (hM x) (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      (by positivity) hM'
    · nlinarith [Real.sq_sqrt hJ',sq_nonneg (Real.sqrt (surfaceJac K H x) - 1)]
    · rw [div_le_iff₀ (by positivity)]
      simpa using h x


end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
