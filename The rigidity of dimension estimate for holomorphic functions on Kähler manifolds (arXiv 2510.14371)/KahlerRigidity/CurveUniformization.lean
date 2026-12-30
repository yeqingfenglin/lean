import KahlerRigidity.CurveUniformizationDescent
import KahlerRigidity.CurveUniformizationModulus

/-!
# Theorem 1.9 for curves, at every finite growth order

On the universal cover, the lifted nonconstant function is proper and
has finite fibers. A logarithmic pole at one zero, followed by Perron
exhaustion and gluing harmonic conjugates, gives another function of
the same growth bound whose zero fiber is a singleton. Successive roots
then yield global holomorphic coordinates. The finite deck projection
is trivial by the fixed-point argument on the complex plane.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Filter Set PoincareMT Metric
open scoped Manifold ContDiff Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace E₁ X] [IsManifold I₁ 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q : X} {d : ℕ} {f : X → ℂ}

/-- A single polynomial growth function uniformizes a simply connected
curve. No simplicity or total ramification hypothesis is needed. -/
theorem curve_uniformization_simply_connected [SimplyConnectedSpace X]
    (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) : BiholomorphicToSpace 1 X := by
  have hh : MDifferentiable I₁ Iℂ f := hf.1
  let _ : ProperSpace X := proper_of_complete hc hd
  let _ : NoncompactSpace X := not_compactSpace_iff.mp (by
    intro hcompact
    obtain ⟨x,y,hxy⟩ := hne
    exact hxy (hh.apply_eq_of_compactSpace x y))
  obtain ⟨p,hp⟩ := K.curve_surjective ha hc hd hb hf hne 0
  obtain ⟨P⟩ := Curve.logPole_exists hh (K.curve_proper ha hc hd hb hf hne) hp
    (K.curve_fiber_bound ha hc hd hb hf hne 0).1
  obtain ⟨G,hG,hzero,M,hM,h⟩ := P.singleton_function
  have hG' : G ∈ O 1 q d := by
    obtain ⟨A,hA,ha'⟩ := (show HasGrowth q d f from hf.2)
    have hs := P.pos
    refine mem_growthSpace.mpr ⟨hG,M * (A + P.s),by positivity,fun y => ?_⟩
    rw [mul_assoc]
    refine (h y).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
    have h₁ : 1 ≤ (1 + dist q y)^d := one_le_pow₀ (by simp)
    rw [add_mul]
    exact max_le ((ha' y).trans (le_add_of_nonneg_right (by positivity)))
      ((le_mul_of_one_le_right hs.le h₁).trans (le_add_of_nonneg_left (by positivity)))
  have hGp := (hzero p).mpr rfl
  have hne' : ∃ x y, G x ≠ G y := by
    obtain ⟨y,hy⟩ := K.curve_surjective ha hc hd hb hf hne 1
    refine ⟨y,p,fun he => one_ne_zero (α:=ℂ) ?_⟩
    exact hy.symm.trans ((congrArg f ((hzero y).mp (he.trans hGp))).trans hp)
  exact K.curve_uniformization_of_singleton ha hc hd hb hG' hne'
    (x:=p) (fun y he => (hzero y).mp (he.trans hGp))

variable [ConnectedSpace X]

/-- Conformal uniformization from one nonconstant holomorphic function
of arbitrary finite polynomial growth. -/
theorem curve_uniformization (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) :
    SimplyConnectedSpace X ∧ BiholomorphicToSpace 1 X := by
  obtain ⟨L⟩ := K.exists_universal_cover ha hc hd
  have hproper := (K.curve_lift_bound hc hd hb hf hne L).1
  apply Curve.biholomorphic_of_proper_cover L.cover L.onto L.complex hproper
  obtain ⟨p,rfl⟩ := L.onto q
  have hh : MDifferentiable I₁ Iℂ f := hf.1
  have hπ := L.complex.mdifferentiable one_ne_zero
  have hf' : f ∘ L.proj ∈ O 1 p d := mem_growthSpace.mpr
    ⟨hh.comp hπ,HasGrowth.pullback hf.2 rfl ((L.distance_lifting hc hd).1 p)⟩
  apply L.structureJ.curve_uniformization_simply_connected L.compatible L.complete L.intrinsic
    (L.nonnegative hb) hf'
  obtain ⟨x,y,hxy⟩ := hne
  obtain ⟨x',rfl⟩ := L.onto x
  obtain ⟨y',rfl⟩ := L.onto y
  exact ⟨x',y',hxy⟩

/-- The third threshold on curves is two, independently of the order. -/
theorem theorem_1_9_curve (ha : K.AtlasCompatible 1) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hsize : N₃ 1 d + 1 ≤ Module.finrank ℂ (O 1 q d)) :
    BiholomorphicToSpace 1 X := by
  obtain ⟨f,hf,hne⟩ := curve_function_of_threshold hsize
  exact (K.curve_uniformization ha hc hd hb hf hne).2

end KahlerRigidity.Liu.ParallelComplexStructure
