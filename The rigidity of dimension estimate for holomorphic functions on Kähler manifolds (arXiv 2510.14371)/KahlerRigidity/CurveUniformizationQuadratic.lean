import KahlerRigidity.CurveUniformizationBranch
import KahlerRigidity.LinearIsometry

/-!
# Theorem 1.9 for curves at quadratic growth

A critical point has local degree at least two. Pullback to the universal
cover preserves the growth bound and the critical point. The valence
estimate upstairs makes a critical fiber a single point. Taking a global
square root therefore gives linear growth and hence an isometry. In the
unramified case properness alone gives global holomorphic coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Filter Set PoincareMT Metric
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace E₁ X] [IsManifold I₁ 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q : X} {d : ℕ} {f : X → ℂ}

omit [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [IsManifold I₁ 1 X] in
private theorem two_of_nonconstant [FiniteDimensional ℂ (O 1 q d)]
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) :
    2 ≤ Module.finrank ℂ (O 1 q d) := by
  have hconst (a : ℂ) : (fun _ => a) ∈ O 1 q d := by
    refine mem_growthSpace.mpr ⟨mdifferentiable_const,‖a‖,norm_nonneg _,fun x => ?_⟩
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))
  let L : (ℂ × ℂ) →ₗ[ℂ] O 1 q d :=
    { toFun := fun z => ⟨_, (O 1 q d).add_mem ((O 1 q d).smul_mem z.1 hf) (hconst z.2)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        change (a.1+b.1)*f x+(a.2+b.2) = (a.1*f x+a.2)+(b.1*f x+b.2)
        ring
      map_smul' := by
        intro c a
        apply Subtype.ext
        funext x
        change c*a.1*f x+c*a.2 = c*(a.1*f x+a.2)
        ring }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x,y,hxy⟩ := hne
    have h (z : X) : a.1 * f z + a.2 = 0 := congrFun (congrArg Subtype.val ha) z
    have h₁ : a.1 = 0 := by
      have hz : a.1 * (f x - f y) = 0 := by
        rw [mul_sub]
        linear_combination h x - h y
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy)
    exact Prod.ext h₁ (by simpa only [h₁,zero_mul,zero_add] using! h x)
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

omit [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [IsManifold I₁ 1 X] in
private theorem growth_root (hd : 0 < d) (hf : f ∈ O 1 q d)
    {u : X → ℂ} (hu : MDifferentiable I₁ Iℂ u) {a : ℂ} (he : ∀ x, u x ^ d = f x - a) :
    u ∈ O 1 q 1 := by
  obtain ⟨M,hM,h⟩ := (show HasGrowth q d f from hf.2)
  let C := M + ‖a‖ + 1
  have hC : 1 ≤ C := by unfold C; linarith [norm_nonneg a]
  have hC' := zero_le_one.trans hC
  refine mem_growthSpace.mpr ⟨hu,C,hC',fun x => ?_⟩
  rw [pow_one]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) hd.ne').mp
  rw [← norm_pow,he,mul_pow]
  have h₁ : ‖a‖ ≤ ‖a‖ * (1 + dist q x)^d :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))
  have h₂ : M + ‖a‖ ≤ C ^ d :=
    (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hC hd.ne')
  exact (norm_sub_le _ _).trans ((add_le_add (h x) h₁).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)))

/-- A point whose local degree reaches the growth bound gives a global
linear growth coordinate on a simply connected curve. -/
theorem curve_flat_of_full_branch [SimplyConnectedSpace X]
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y)
    {x : X} {m : ℕ} {r : X → ℂ} (hm : 0 < m) (hmd : d ≤ m)
    (hop : map r (𝓝 x) = 𝓝 0)
    (hr : ∀ᶠ z in 𝓝 x, r z ^ m = f z - f x ∧ MDifferentiableAt I₁ Iℂ r z) :
    FlatAt 1 q := by
  obtain ⟨rfl,huniq⟩ := Curve.unique_fiber_of_maximal_branch hm hop (hr.mono fun _ h => h.1)
    (K.curve_open ha hc hd hb hf hne) (K.curve_fiber_bound ha hc hd hb hf hne) hmd
  have hh : MDifferentiable I₁ Iℂ f := hf.1
  obtain ⟨G,hG,hpow⟩ := Curve.global_root (f:=fun z => f z - f x) hm
    (hh.sub mdifferentiable_const) (fun z he => huniq z (sub_eq_zero.mp he)) hr
  have hG' := growth_root hm hf hG hpow
  let _ : FiniteDimensional ℂ (O 1 q 1) := (K.orderBound_complete ha hc hd hb q).finite _
  apply K.linear_growth_isometry (m:=1) ha rfl hc hd hb
  refine two_of_nonconstant hG' ?_
  obtain ⟨z,w,hzw⟩ := hne
  refine ⟨z,w,fun he => hzw ?_⟩
  exact sub_left_inj.mp ((hpow z).symm.trans (by rw [he,hpow]))

/-- Theorem 1.9 on curves through the quadratic growth threshold.

If the selected function has no critical point, properness gives a
one-sheeted covering of the plane. Otherwise its lift has a critical
point of degree at least two. The valence bound makes the degree exactly
two, with a unique point above the branch value. Gluing the square root
then reduces to the exact linear threshold on the universal cover. -/
theorem theorem_1_9_curve_quadratic (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hpos : 1 ≤ d) (hle : d ≤ 2)
    (hsize : N₃ 1 d + 1 ≤ Module.finrank ℂ (O 1 q d)) :
    BiholomorphicToSpace 1 X := by
  obtain ⟨f,hf,hne⟩ := curve_function_of_threshold hsize
  by_cases hreg : ∀ x, mfderiv I₁ Iℂ f x ≠ 0
  · exact K.curve_uniformization_of_regular ha hc hd hb hf hne
      (fun x => Curve.regular_of_derivative_ne_zero (hreg x))
  push Not at hreg
  obtain ⟨x,hx⟩ := hreg
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  obtain ⟨p,rfl⟩ := L.onto q
  obtain ⟨y,rfl⟩ := L.onto x
  have hh : MDifferentiable I₁ Iℂ f := hf.1
  have hπ := L.complex.mdifferentiable one_ne_zero
  have hf' : f ∘ L.proj ∈ O 1 p d := mem_growthSpace.mpr
    ⟨hh.comp hπ,HasGrowth.pullback hf.2 rfl ((L.distance_lifting hc hd).1 p)⟩
  have hne' : ∃ x y, (f ∘ L.proj) x ≠ (f ∘ L.proj) y := by
    obtain ⟨a,b,hab⟩ := hne
    obtain ⟨a',rfl⟩ := L.onto a
    obtain ⟨b',rfl⟩ := L.onto b
    exact ⟨a',b',hab⟩
  have hcrit : mfderiv I₁ Iℂ (f ∘ L.proj) y = 0 := by
    rw [mfderiv_comp _ (hh _) (hπ y),hx]
    simp
  obtain ⟨m,r,hm,hop,hr⟩ := Curve.critical_power (hh.comp hπ)
    (L.structureJ.curve_open L.compatible L.complete L.intrinsic (L.nonnegative hb) hf' hne')
    hcrit
  have hflat := L.structureJ.curve_flat_of_full_branch L.compatible L.complete L.intrinsic
    (L.nonnegative hb) hf' hne' (by omega : 0 < m) (hle.trans hm) hop hr
  have hflat' := (L.flat_cover hc hd hflat le_rfl hpos hsize).2
  exact K.theorem_1_9_linear (m:=1) ha rfl hc hd hb (p:=L.proj p)
    (by rw [hflat'.dimension]; decide)

end KahlerRigidity.Liu.ParallelComplexStructure
