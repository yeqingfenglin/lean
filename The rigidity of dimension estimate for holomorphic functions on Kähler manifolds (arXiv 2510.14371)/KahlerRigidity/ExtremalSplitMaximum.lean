/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,

PoincareLib/Analysis/Parabolic/CompactMaximum.lean (endpoint derivative).
-/
import KahlerRigidity.ExtremalSplitSpacetime

/-!
# Localizing the lowest eigenvalue by a scalar perturbation

The maximum is taken on closed positive-time slabs. The scalar Li--Yau
bound controls the cross term created by the radial cutoff. The final
bound has leading constant one, as needed in the equality case.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit


private theorem deriv_nonneg {u : ℝ → ℝ} {r a b t : ℝ}
    (ht : t ∈ Ioc a b) (hmax : IsMaxOn u (Icc a b) t) (hd : HasDerivAt u r t) :
    0 ≤ r := by
  have hcone : a - t ∈ posTangentConeAt (Icc a b) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset ⟨ht.1.le, ht.2⟩ ⟨le_rfl, ht.1.le.trans ht.2⟩)
  have h := hmax.localize.hasFDerivWithinAt_nonpos
    hd.hasDerivWithinAt.hasFDerivWithinAt hcone
  change (a - t) * r ≤ 0 at h
  nlinarith [ht.1]

theorem spatial_estimate {θ q qt c l w ε M t L C : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hq : 0 < q) (hε : 0 < ε)
    (ht : 0 < t) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (he : q = (-1) * c - (2*ε)*l)
    (hly : w - 2*l ≤ M / t) (hpar : qt + c^2 ≤ L)
    (hcut : θ^2 * L ≤ C * (θ*q) + (θ*q) * (θ*w / ε⁻¹)) :
    θ^2 * qt ≤ (C + 2 * ε * M / t) * (θ*q) - (θ*q)^2 := by
  have hnew : q^2 + ε*q*w - 2*ε*q*(M/t) ≤ c^2 := by
    have h₀ := mul_le_mul_of_nonneg_left hly (show 0 ≤ 2 * ε * q by positivity)
    have h₁ := congrArg (fun z => 2*q*z) he
    linarith only [sq_nonneg (q+c), h₀, h₁, show 0 ≤ ε*q*w by positivity]
  have hscale : θ^2 * (2*ε*q*(M/t)) ≤ (2*ε*M/t) * (θ*q) := by
    have h := mul_le_of_le_one_left (show 0 ≤ (2*ε*M/t)*(θ*q) by positivity) hθ'
    exact le_trans (le_of_eq (show θ^2 * (2*ε*q*(M/t)) = θ * ((2*ε*M/t)*(θ*q)) by ring)) h
  rw [div_inv_eq_mul] at hcut
  linarith only [hcut,hscale,mul_le_mul_of_nonneg_left hpar (sq_nonneg θ),
    mul_le_mul_of_nonneg_left hnew (sq_nonneg θ)]

private theorem temporal_estimate {θ q qt ε M a b t C : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hq : 0 < q) (hε : 0 < ε)
    (ha : 0 < a) (ht : t ∈ Ioc a b) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (htime : 0 ≤ q + (t-a)*qt)
    (hspa : θ^2 * qt ≤ (C + 2 * ε * M / t) * (θ*q) - (θ*q)^2) :
    (t-a)*θ*q ≤ 1 + C*b + 2*ε*M := by
  have ht₀ := ha.trans ht.1
  have hta := sub_pos.mpr ht.1
  have hqθ := mul_pos hθ hq
  have htime' := mul_nonneg (sq_nonneg θ) htime
  have hspa' := mul_le_mul_of_nonneg_left hspa hta.le
  have hscale : (t-a)*(2*ε*M/t) ≤ 2*ε*M := by
    rw [← mul_div_assoc,div_le_iff₀ ht₀]
    linarith only [show 0 ≤ a*(2*ε*M) by positivity]
  have h₁ : θ + (t-a)*C + (t-a)*(2*ε*M/t) ≤ 1 + C*b + 2*ε*M := by
    linarith only [hθ',hscale,mul_le_mul_of_nonneg_right
      (show t-a ≤ b by linarith [ht.2]) hC]
  apply (mul_le_mul_iff_left₀ hqθ).mp
  linarith only [htime',hspa',mul_le_mul_of_nonneg_right h₁ hqθ.le]

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)

open Liu

variable {f : ℝ × X → ℝ}

/-- A purely localized estimate. The only geometric input here is the
differential inequality at positive spatial maxima over the unit sphere. -/
theorem perturbed_local_estimate (K : ParallelComplexStructure D) (hf : LogHeat D f)
    {ε C M : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {θ : X → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθ₀ : ∀ x, θ x ∈ Icc 0 1)
    (hspatial : ∀ t, 0 < t → ∀ x (v : TX x), g.inner x v v = 1 →
      0 < θ x → 0 < perturbed K f ε t x v →
      (∀ y (w : TX y), g.inner y w w = 1 →
        θ y * perturbed K f ε t y w ≤ θ x * perturbed K f ε t x v) →
      ∃ qt : ℝ, HasDerivAt (fun s => perturbed K f ε s x v) qt t ∧
        θ x ^ 2 * qt ≤ (C + 2*ε*M/t) * (θ x * perturbed K f ε t x v) -
          (θ x * perturbed K f ε t x v)^2)
    {b : ℝ} (hb : 0 < b) (p : X) (u : TX p) (hu : g.inner p u u = 1) :
    b * θ p * perturbed K f ε b p u ≤ 1 + C*b + 2*ε*M := by
  have hlim : Tendsto (fun a => (b-a) * θ p * perturbed K f ε b p u)
      (𝓝[>] 0) (𝓝 (b * θ p * perturbed K f ε b p u)) := by
    have h : ContinuousAt (fun a => (b-a) * θ p * perturbed K f ε b p u) 0 := by
      fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hb] with a ha
  by_cases hpos : 0 < (b-a) * θ p * perturbed K f ε b p u
  · have hp : p ∈ tsupport θ := by
      by_contra h
      rw [image_eq_zero_of_notMem_tsupport h,mul_zero,zero_mul] at hpos
      exact lt_irrefl _ hpos
    have hmem : (b-a)*θ p*perturbed K f ε b p u ∈ cutValues K f ε a b θ :=
      ⟨b,⟨ha.2.le,le_rfl⟩,p,hp,u,hu,rfl⟩
    obtain ⟨r,⟨t,ht,x,hx,v,hv,rfl⟩,hr⟩ :=
      (compact_cutValues K hf ε ha.1 b hθ hc).exists_isMaxOn ⟨_,hmem⟩ continuousOn_id
    have hle : (b-a)*θ p*perturbed K f ε b p u ≤
        (t-a)*θ x*perturbed K f ε t x v := hr hmem
    have hmax := hpos.trans_le hle
    have hat : a < t := lt_of_le_of_ne ht.1 (by
      intro e
      rw [e,sub_self,zero_mul,zero_mul] at hmax
      exact lt_irrefl _ hmax)
    have hθx : 0 < θ x := lt_of_le_of_ne (hθ₀ x).1 (by
      intro e
      rw [←e,mul_zero,zero_mul] at hmax
      exact lt_irrefl _ hmax)
    have hqt := (mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hat) hθx)).mp hmax
    have hsp (y : X) (w : TX y) (hw : g.inner y w w = 1) :
        θ y * perturbed K f ε t y w ≤ θ x * perturbed K f ε t x v := by
      by_cases hy : y ∈ tsupport θ
      · apply (mul_le_mul_iff_right₀ (sub_pos.mpr hat)).mp
        rw [←mul_assoc,←mul_assoc]
        exact hr (show (t-a)*θ y*perturbed K f ε t y w ∈ cutValues K f ε a b θ
          from ⟨t,ht,y,hy,w,hw,rfl⟩)
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact (mul_pos hθx hqt).le
    obtain ⟨qt,hder,hspa⟩ := hspatial t (ha.1.trans hat) x v hv hθx hqt hsp
    have htime : IsMaxOn (fun s => (s-a)*perturbed K f ε s x v) (Icc a b) t := by
      intro s hs
      apply (mul_le_mul_iff_left₀ hθx).mp
      rw [mul_right_comm,mul_right_comm (t-a)]
      exact hr (show (s-a)*θ x*perturbed K f ε s x v ∈ cutValues K f ε a b θ
        from ⟨s,hs,x,hx,v,hv,rfl⟩)
    have hd : 0 ≤ perturbed K f ε t x v + (t-a)*qt := by
      simpa using deriv_nonneg ⟨hat,ht.2⟩ htime (((hasDerivAt_id t).sub_const a).mul hder)
    exact hle.trans (temporal_estimate hθx (hθ₀ x).2 hqt hε ha.1 ⟨hat,ht.2⟩ hM hC hd hspa)
  exact (le_of_not_gt hpos).trans (by positivity)

end KahlerRigidity.ExtremalSplit
