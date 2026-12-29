/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0. See licenses/PoincareLib-LICENSE.txt
and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,
PoincareLib/Geometry/Riemannian/Coordinates/Harmonic/Classical.lean.
Here the Poisson equation has an arbitrary smooth forcing term.
-/
import PoincareLib.Geometry.Riemannian.Coordinates.Harmonic.Classical

/-!
# Identifying the classical Poisson equation of a smooth representative
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open PoincareMT.LeviCivitaData.Dirichlet
open scoped InnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [T3Space X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] {g : RiemannianMetric n X} {D : LeviCivitaData g}
  {Ω : Set X}

theorem poisson_of_smooth_distributional (D : LeviCivitaData g) (hΩ : IsOpen Ω)
    {u q : X → ℝ} (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω)
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    (hweak : ∀ f : EnergyTest D Ω,
      (∫ y, u y * D.laplacian f y ∂g.volumeMeasure) =
        -(∫ y, q y * f y ∂g.volumeMeasure)) :
    ∀ x ∈ Ω, D.laplacian u x = -q x := by
  intro x hx
  obtain ⟨V,hVs,hVc,_,hVu⟩ := exists_compact_smooth_germ hΩ hu hx
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (inter_mem (hΩ.mem_nhds hx) hVu)
  let R : X → ℝ := fun y => D.laplacian V y + q y
  have hR : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ R := (D.contMDiff_laplacian hVs).add hq
  let f : EnergyTest D Ω := ⟨fun y => b y * R y,b.contMDiff.mul hR,
    b.hasCompactSupport.mul_right,tsupport_mul_subset_left.trans (fun _ hy => (hb hy).1)⟩
  have htest : (∫ y, V y * D.laplacian f y ∂g.volumeMeasure) =
      -(∫ y, q y * f y ∂g.volumeMeasure) := by
    rw [← hweak f]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport (D.laplacian f)
    · rw [(hb (tsupport_mul_subset_left (D.tsupport_laplacian_subset f hy))).2]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hgreen := integral_mul_laplacian_comm_of_compact_tests (D := D)
    f.smooth hVs f.hasCompactSupport hVc
  have hz : (∫ y, b y * (R y * R y) ∂g.volumeMeasure) = 0 := by
    calc
      _ = ∫ y, (f y * D.laplacian V y + q y * f y) ∂g.volumeMeasure := by
        congr 1
        funext y
        change b y * (R y * R y) = b y * R y * D.laplacian V y + q y * (b y * R y)
        unfold R
        ring
      _ = 0 := by
        rw [integral_add (f := fun y => f y * D.laplacian V y) (g := fun y => q y * f y)
          ((f.smooth.continuous.mul (D.contMDiff_laplacian hVs).continuous).integrable_of_hasCompactSupport
            f.hasCompactSupport.mul_right)
          ((hq.continuous.mul f.smooth.continuous).integrable_of_hasCompactSupport
            f.hasCompactSupport.mul_left),hgreen,htest,neg_add_cancel]
  have hxR : R x = 0 := by
    by_contra hne
    let _ : g.volumeMeasure.IsOpenPosMeasure := volumeMeasure_isOpenPosMeasure
    have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := g.volumeMeasure)
      (b.continuous.mul (hR.continuous.mul hR.continuous))
      ((b.continuous.mul (hR.continuous.mul hR.continuous)).integrable_of_hasCompactSupport
        b.hasCompactSupport.mul_right) (fun y => mul_nonneg b.nonneg (mul_self_nonneg _))
      (x := x) (by simpa only [Pi.mul_apply,b.eq_one,one_mul] using mul_ne_zero hne hne)
    exact hpos.ne' hz
  rw [← D.laplacian_eq_of_eventuallyEq hVu]
  exact eq_neg_of_add_eq_zero_left hxR

theorem poisson_of_weak_solution [PreconnectedSpace X] {P : ℝ}
    (hΩ : IsOpen Ω) (hP₀ : 0 ≤ P) (hP : HasTestPoincare D Ω P)
    (q : EnergyTest D univ) {u : X → ℝ}
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u Ω)
    (he : u =ᵐ[g.volumeMeasure.restrict Ω] (toL2 D Ω
      (weakPoisson D Ω hP₀ hP (testToL2 D univ q)) : X → ℝ)) :
    ∀ x ∈ Ω, D.laplacian u x = -q x := by
  apply poisson_of_smooth_distributional D hΩ hu q.smooth
  intro f
  have h := weakPoisson_distributional hP₀ hP (testToL2 D univ q) f
  rw [inner_laplacianLp_eq_integral] at h
  have hq : ⟪testToL2 D univ q,testToL2 D Ω f⟫_ℝ =
      ∫ y, q y * f y ∂g.volumeMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [q.memLp.coeFn_toLp,f.memLp.coeFn_toLp] with y hy hy'
    change inner ℝ ((testToL2 D univ q) y) ((testToL2 D Ω f) y) = q y * f y
    rw [show (testToL2 D univ q) y = q y from hy,show (testToL2 D Ω f) y = f y from hy']
    simp [mul_comm]
  rw [hq] at h
  have ht := integral_mul_eq_of_ae_eq_on hΩ he
    ((D.tsupport_laplacian_subset f).trans f.support_subset)
  simp only [mul_comm] at ht h ⊢
  exact ht.trans h

end CheegerColding
