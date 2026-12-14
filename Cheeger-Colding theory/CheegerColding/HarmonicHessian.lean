import CheegerColding.HarmonicGradientMaximum
import PoincareLib.Geometry.Riemannian.ScalarOperators.Locality
import PoincareLib.Geometry.Riemannian.Measure.Green.CompactSupport
import PoincareLib.Geometry.Riemannian.ScalarOperators.Hessian.Norm
import PoincareLib.Geometry.Riemannian.ScalarOperators.Divergence.Regularity

/-!
# A weighted Hessian estimate for harmonic functions

The cutoff is arbitrary. Subtracting one from the energy in the Green
identity isolates the error term that must be small in almost splitting.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding
open GradientEstimate

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

/-- Squared Hilbert norm of the Hessian in the metric orthonormal frame. -/
def hessianSq (D : LeviCivitaData g) (u : X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ j, (D.hessian u x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2

/-- Weighted Bochner inequality with a gradient defect. Only harmonicity
and the Ricci lower bound on the open set containing the support are used. -/
theorem harmonic_hessian_estimate (D : LeviCivitaData g) {k : ℝ} {U : Set X}
    (hU : IsOpen U) (hRic : ∀ y ∈ U, ∀ v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    {u χ : X → ℝ} (hu : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u)
    (hh : ∀ y ∈ U, D.laplacian u y = 0)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (hn : ∀ x, 0 ≤ χ x) :
    2 * (∫ x, χ x * hessianSq D u x ∂g.volumeMeasure) ≤
      (∫ x, (energy D u x - 1) * D.laplacian χ x ∂g.volumeMeasure) +
      2 * (m:ℝ) * k^2 * (∫ x, χ x * energy D u x ∂g.volumeMeasure) := by
  have he := smooth_energy D hu
  have hd : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ (fun x => energy D u x - 1) :=
    he.sub contMDiff_const
  have hint {v : X → ℝ} (hv : Continuous v) :
      Integrable (fun x => χ x * v x) g.volumeMeasure :=
    (hχ.continuous.mul hv).integrable_of_hasCompactSupport (hc.mul_right)
  have hH : Continuous (hessianSq D u) := (D.contMDiff_hessian_normSq hu).continuous
  have hΔ := hint (D.continuous_laplacian hd)
  have hE := (hint he.continuous).const_mul (2 * (m:ℝ)*k^2)
  rw [← D.integral_mul_laplacian_comm_of_hasCompactSupport_left hχ hd hc,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hΔ hE]
  refine integral_mono ((hint hH).const_mul _) (hΔ.add hE) ?_
  intro x
  dsimp only
  by_cases hx : x ∈ tsupport χ
  · have hxU := hs hx
    have hz : D.laplacian u =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [hU.mem_nhds hxU] with y hy using hh y hy
    have hc₁ : D.laplacian (fun _ => (1:ℝ)) x ≤ 0 :=
      D.laplacian_nonpos_of_isLocalMax contMDiff_const (Eventually.of_forall fun _ => le_rfl)
    have hpt : 2 * hessianSq D u x ≤
        D.laplacian (fun y => energy D u y - 1) x + 2 * (m:ℝ)*k^2 * energy D u x := by
      rw [D.laplacian_sub he (contMDiff_const (c := (1:ℝ)))]
      unfold hessianSq energy
      rw [D.bochner_identity hu, Poincare.mvfderiv_eq_of_eventuallyEq hz, mvfderiv_const, zero_apply]
      linarith only [hRic x hxU (D.gradient u x),hc₁]
    linarith only [mul_le_mul_of_nonneg_left hpt (hn x)]
  · have hzero : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    simp [hzero]

variable [ProperSpace X]

/-- Local version for harmonic replacements. The function may lack
regularity outside U. A smooth cutoff extends it without changing the
germ on the support of the test function. -/
theorem local_harmonic_hessian_estimate (D : LeviCivitaData g) {k : ℝ} {U : Set X}
    (hU : IsOpen U) (hRic : ∀ y ∈ U, ∀ v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    {u χ : X → ℝ} (hu : ContMDiffOn (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ u U)
    (hh : ∀ y ∈ U, D.laplacian u y = 0)
    (hχ : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (hn : ∀ x, 0 ≤ χ x) :
    2 * (∫ x, χ x * hessianSq D u x ∂g.volumeMeasure) ≤
      (∫ x, (energy D u x - 1) * D.laplacian χ x ∂g.volumeMeasure) +
      2 * (m:ℝ) * k^2 * (∫ x, χ x * energy D u x ∂g.volumeMeasure) := by
  obtain ⟨ρ,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (𝓡 (m+1)) hU.isClosed_compl (isClosed_tsupport χ) (disjoint_compl_left_iff.mpr hs)
  let V := U ∩ interior {x : X | ρ x = 1}
  have hV := hU.inter (isOpen_interior (s := {x : X | ρ x = 1}))
  have hv : tsupport χ ⊆ V := by
    intro x hx
    exact ⟨hs hx,mem_interior_iff_mem_nhds.mpr (h₁.filter_mono (nhds_le_nhdsSet hx))⟩
  let v (x : X) := ρ x * u x
  have hsm : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ v := by
    intro x
    by_cases hx : x ∈ U
    · exact (ρ.contMDiff x).mul (hu.contMDiffAt (hU.mem_nhds hx))
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      simp only [v,hy,zero_mul]
  have heq (x) (hx : x ∈ V) : v =ᶠ[𝓝 x] u := by
    filter_upwards [hV.mem_nhds hx] with y hy
    have he : ρ y = 1 := (show y ∈ {x : X | ρ x = 1} from interior_subset hy.2)
    simp [v,he]
  have hhar : ∀ y ∈ V, D.laplacian v y = 0 := by
    intro y hy
    rw [D.laplacian_eq_of_eventuallyEq (heq y hy),hh y hy.1]
  have hE (x) (hx : x ∈ tsupport χ) : energy D v x = energy D u x := by
    simp only [energy,LeviCivitaData.gradient,Poincare.mvfderiv_eq_of_eventuallyEq (heq x (hv hx))]
  have hmul (a b w : X → ℝ) (hw : tsupport w ⊆ tsupport χ)
      (he : ∀ x ∈ tsupport χ, a x = b x) :
      (fun x => w x * a x) = (fun x => w x * b x) := by
    ext x
    by_cases hx : x ∈ tsupport χ
    · rw [he x hx]
    · have hz : w x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hw x) hx)).self_of_nhds
      simp [hz]
  have hess : ∀ x ∈ tsupport χ, hessianSq D v x = hessianSq D u x := by
    intro x hx
    simp only [hessianSq,D.hessian_eq_of_eventuallyEq (heq x (hv hx))]
  have hdef := hmul (fun x => energy D v x - 1) (fun x => energy D u x - 1)
    (D.laplacian χ) (D.tsupport_laplacian_subset χ) (fun x hx => by rw [hE x hx])
  have h := harmonic_hessian_estimate D hV (fun y hy => hRic y hy.1) hsm hhar hχ hc hv hn
  rw [hmul _ _ χ (Subset.refl _) hess, hmul _ _ χ (Subset.refl _) hE] at h
  have hswap : (fun x => (energy D v x - 1) * D.laplacian χ x) =
      (fun x => (energy D u x - 1) * D.laplacian χ x) := by
    ext x
    rw [mul_comm,mul_comm (energy D u x - 1)]
    exact congrFun hdef x
  rw [hswap] at h
  exact h

end CheegerColding
