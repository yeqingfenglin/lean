/-
Copyright (c) 2026 The PoincareLib contributors.
Released under the Apache License 2.0 as described in the file LICENSE.
See licenses/PoincareLib-LICENSE.txt and licenses/PoincareLib-NOTICE.txt.
Adapted from PoincareConjecture revision 62db01af9388dc1d9b56b66d6674f4c09b2318a2,

PoincareLib/Geometry/Riemannian/Heat/Kernel/LiYau/DistanceBound.lean (radial cutoff).
-/
import KahlerRigidity.ExtremalSplitLocal
import KahlerRigidity.ExtremalSplitDefect
import PoincareLib.Geometry.Riemannian.Heat.Kernel.LiYau.GlobalBound

/-!
# Matrix Harnack estimate without bounded curvature

We let the radius go to infinity first, then the perturbation go to zero.
The scalar Li--Yau bound and the distance Laplacian comparison are the
only estimates at infinity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu

variable [MeasurableSpace X] [BorelSpace X] {p : X} {H : ℝ × X → ℝ}

theorem HeatDensity.logHeat (h : HeatDensity D p H) : LogHeat D (Real.log ∘ H) :=
  ⟨fun t ht x => contMDiffAt_log_of_pos (h.smoothAt ht x) (h.positive t ht x),
    fun t ht => D.hasDerivAt_log_heat (h.smoothAt ht) (h.positive t ht) (h.equation t ht)⟩

end KahlerRigidity.ExtremalSplit

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory Liu
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [PreconnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "TX" => TangentSpace (𝓡 (m+1))

theorem global_perturbed (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hm : 0 < m) (hc : MetricComplete g)
    {f : ℝ × X → ℝ} (hf : LogHeat D f)
    {M : ℝ} (hM : 0 ≤ M)
    (hly : ∀ t, 0 < t → ∀ x, energy D (fun y => f (t,y)) x - 2*speed f t x ≤ M/t)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (x : X) (v : TX x) (hv : g.inner x v v = 1) :
    t * perturbed K f ε t x v ≤ 1 + 2 * ε * M := by
  let : ConnectedSpace X := ⟨⟨x⟩⟩
  obtain ⟨χ,A,B,C,hA,hB,hC,hχ,hanti,hχ01,hone,hzero,hdA,hdB,hdC⟩ :=
    Poincare.Analysis.exists_radial_cutoff_profile
  have hself : g.edist x x = 0 := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 (m+1)) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
  have hsupport := g.exists_distance_laplacian_upper_support D hm hc
    (le_refl (0 : ℝ)) (by simpa using K.ricci_nonneg hb)
  let C₀ := B + C * (2*m) + 2*A + ε⁻¹*A
  have hbound (r : ℝ) (hr : 0 < r) :
      t * perturbed K f ε t x v ≤ 1 + C₀/r^2*t + 2*ε*M := by
    let a := A / r^2
    let b := B / r^2 + C * (2 * m / r + (m:ℝ) * 0) / r
    let θ := fun y => χ ((g.edist x y).toReal / r)
    have hs := g.radial_cutoff_lower_supports_of_distance_supports D x hχ hanti hone
      hA.le hB.le hC.le (Nat.cast_nonneg m) (le_refl (0:ℝ)) hr hdA hdB hdC
      (fun y hy => hsupport x y (by
        intro he; subst y; rw [hself,ENNReal.toReal_zero] at hy; linarith))
    have ha : 0 ≤ a := by unfold a; positivity
    have hb' : 0 ≤ b + 2*a + ε⁻¹*a := by unfold a b; positivity
    have hθ : Continuous θ := hχ.continuous.comp ((g.continuous_toReal_edist x).div_const r)
    have hcomp : HasCompactSupport θ := g.hasCompactSupport_radial_cutoff hc x hr hzero
    have hbound := perturbed_local_estimate K hf hε hb' hM hθ hcomp (fun y => hχ01 _)
      (fun s hs' y w hw hy hq hmax =>
        local_spatial_estimate K hb hf hε ha hM hs' hw (hly s hs' y)
          hy (hχ01 _).2 (hs y) hq hmax) ht x v hv
    have he : b + 2*a + ε⁻¹*a = C₀ / r^2 := by
      unfold a b C₀
      field_simp
      ring
    rw [he] at hbound
    simpa only [θ,hself,ENNReal.toReal_zero,zero_div,hone 0 (by norm_num),mul_one] using hbound
  have hlim : Tendsto (fun r : ℝ => 1 + C₀/r^2*t + 2*ε*M) atTop (𝓝 (1 + 2 * ε * M)) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero]
      using (((tendsto_const_nhds (x := (1:ℝ))).add
        (((tendsto_const_nhds (x := C₀)).mul h).mul
          (tendsto_const_nhds (x := t)))).add (tendsto_const_nhds (x := 2*ε*M)))
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun r hr => hbound r (by linarith)⟩)

variable [MeasurableSpace X] [BorelSpace X] {p : X} {H : ℝ × X → ℝ}

/-- Sharp complex matrix Li--Yau estimate for the heat density. -/
theorem HeatDensity.matrix (h : HeatDensity D p H) (K : ParallelComplexStructure D)
    (hb : K.NonnegativeBisectional) (hm : 0 < m) (hc : MetricComplete g) :
    MatrixHarnack K H := by
  let f := Real.log ∘ H
  let M := 4 * ((m+1 : ℕ) : ℝ)
  have hly (s : ℝ) (hs : 0 < s) (y : X) :
      energy D (fun z => f (s,z)) y - 2 * speed f s y ≤ M / s := by
    have h₁ := D.liYau_bound_of_ricci_lower hm hc (le_refl (0 : ℝ))
      (by simpa using K.ricci_nonneg hb) h.smooth h.positive h.equation hs y
    rw [mul_zero,mul_zero,add_zero] at h₁
    exact h₁
  intro t ht x w
  let F := fun y => f (t,y)
  have hunit (v : TX x) (hv : g.inner x v v = 1) : -(1/t) ≤ K.planeTrace F x v := by
    have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ),
        t * perturbed K f ε t x v ≤ 1 + 2*ε*M := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact global_perturbed K hb hm hc h.logHeat (show 0 ≤ M by unfold M; positivity)
        hly hε ht x v hv
    have h₁ : ContinuousAt (fun ε => t * perturbed K f ε t x v) 0 := by
      unfold perturbed
      fun_prop
    have h₂ : ContinuousAt (fun ε : ℝ => 1 + 2*ε*M) 0 := by fun_prop
    have h₃ := le_of_tendsto_of_tendsto
      (h₁.tendsto.mono_left nhdsWithin_le_nhds) (h₂.tendsto.mono_left nhdsWithin_le_nhds) hev
    change t * ((-1)*K.planeTrace F x v - (2*0) * speed f t x) ≤ 1 + 2*0*M at h₃
    rw [←neg_div,div_le_iff₀ ht]
    linarith only [h₃]
  have h₀ := minimum_trace K (h.logHeat.slice ht) (-(1/t)) hunit w
  change 0 ≤ K.planeTrace F x w + g.inner x w w / t
  change -(1/t) * g.inner x w w ≤ K.planeTrace F x w at h₀
  rw [show -(1/t) * g.inner x w w = -(g.inner x w w/t) by ring] at h₀
  linarith only [h₀]


end KahlerRigidity.ExtremalSplit
