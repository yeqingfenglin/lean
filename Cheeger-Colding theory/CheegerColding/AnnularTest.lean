/-
Copyright (c) 2026 The PoincareLib contributors.
The scalar extension argument is adapted from PoincareConjecture
62db01af9388dc1d9b56b66d6674f4c09b2318a2.
-/
import CheegerColding.DistanceSupport
import CheegerColding.Excess
import CheegerColding.RadialProfile
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition
import PoincareLib.Geometry.Riemannian.ScalarOperators.Extrema
import PoincareLib.Geometry.Riemannian.ScalarOperators.Linearity
import PoincareLib.Geometry.Manifold.ContDiff.Extension

/-! # Abresch–Gromoll comparison at a possible interior contact -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter Metric Set
open scoped Manifold ContDiff Bundle Topology

namespace CheegerColding

/-- Extend a scalar germ for use with the global Laplacian chain rule.
Adapted from PoincareLib, Geometry/Manifold/ContDiff/Extension.lean. -/
private theorem extend_profile (j : ℕ) (R B : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 t] radialProfile j R B := by
  let P := radialProfile j R B
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ P (Ioi 0) :=
    contMDiffOn_iff_contDiffOn.mpr (radialProfile.smooth j R B)
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ)) t).mem_iff.mp
    (isOpen_Ioi.mem_nhds ht)
  refine ⟨fun y => χ y * P y, contMDiff_iff_contDiff.mp ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · exact χ.contMDiffAt.smul (hp.contMDiffAt (isOpen_Ioi.mem_nhds hy))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hχ h))
      filter_upwards [hz] with z hz
      simp [hz]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [P,hy]

variable {m j : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {k R B : ℝ} {p q x z : X}

/-- A Laplacian comparison valid across all three cut loci. -/
theorem annular_contact
    (D : LeviCivitaData g) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hk : 0 ≤ k) (hRic : ∀ y v, -(m:ℝ)*k^2*g.inner y v v ≤ D.ricci y v v)
    (hj : 0 < j) (hb : 0 < B)
    (hp : p ≠ z) (hq : q ≠ z) (ht : 0 < dist x z) (hr : dist x z < R)
    (hmax : IsLocalMax (fun y => radialProfile j R B (dist x y) - excess p q y) z) :
    deriv (radialProfile j R B) (dist x z) * ((m:ℝ)/dist x z + m*k) +
      deriv (deriv (radialProfile j R B)) (dist x z) ≤
      (m:ℝ)/dist p z + m*k + ((m:ℝ)/dist q z + m*k) := by
  let P := radialProfile j R B
  let r := dist x z
  let L (a : X) := (m:ℝ) / dist a z + m*k
  have hneg : deriv P r < 0 := radialProfile.slope_neg hj hb ht hr
  obtain ⟨G,hG,hGP⟩ := extend_profile j R B ht
  change deriv P r * L x + deriv (deriv P) r ≤ L p + L q
  by_contra! hbad
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      L p + ε + (L q + ε) < deriv P r * (L x + ε) + deriv (deriv P) r := by
    have h₁ : Continuous (fun ε => L p + ε + (L q + ε)) := by fun_prop
    have h₂ : Continuous (fun ε => deriv P r * (L x + ε) + deriv (deriv P) r) := by fun_prop
    exact (h₁.continuousAt.eventually_lt h₂.continuousAt
      (by simpa using hbad)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,hε,hstrict⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and hsmall).exists
  obtain ⟨F,hF,hFz,hxF,hunit,hΔF⟩ := distance_support D hm hc hd hk hRic x z (dist_pos.mp ht) hε
  obtain ⟨U,hU,hUz,hpU,_,hΔU⟩ := distance_support D hm hc hd hk hRic p z hp hε
  obtain ⟨V,hV,hVz,hqV,_,hΔV⟩ := distance_support D hm hc hd hk hRic q z hq hε
  have hF' : Tendsto F (𝓝 z) (𝓝 (dist x z)) := hFz ▸ hF.continuous.tendsto z
  have hm' : IsLocalMax (fun y => G (F y) - (U y + V y)) z := by
    filter_upwards [hmax,hxF,hpU,hqV,hF'.eventually hGP,hF'.eventually (gt_mem_nhds hr),
      (continuous_const.dist continuous_id : Continuous (fun y => dist x y)).continuousAt.eventually
        (lt_mem_nhds ht)] with y hmy hyx hyp hyq he hfr hxy
    rw [hFz,hUz,hVz,hGP.self_of_nhds,he]
    have hx' : 0 < dist x y := hxy
    have hle := (radialProfile.strictAnti (R := R) hj hb).antitoneOn
      ⟨hx',hyx.trans hfr.le⟩ ⟨hx'.trans_le hyx,hfr.le⟩ hyx
    change radialProfile j R B (dist x y) - excess p q y ≤
      radialProfile j R B (dist x z) - excess p q z at hmy
    unfold excess at hmy
    linarith only [hle,hmy,hyp,hyq]
  have hΔ := D.laplacian_nonpos_of_isLocalMax
    (f := fun y => (G ∘ F) y - (U y + V y))
    ((hG.contMDiff.comp hF).sub (hU.add hV)) hm'
  rw [D.laplacian_sub (h := fun y => U y + V y) (hG.contMDiff.comp hF) (hU.add hV), D.laplacian_add hU hV,
      D.laplacian_comp hF hG, hunit, mul_one, hFz,
      hGP.deriv.self_of_nhds,hGP.deriv.deriv.self_of_nhds] at hΔ
  have hu : deriv P r * (L x + ε) ≤ deriv P r * D.laplacian F z :=
    mul_le_mul_of_nonpos_left hΔF hneg.le
  dsimp only [L,P,r] at hstrict hu
  linarith only [hstrict,hΔ,hΔU,hΔV,hu]

end CheegerColding
