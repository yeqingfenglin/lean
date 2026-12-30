import KahlerRigidity.ExtremalSplitFrame

/-!
# Flatness turns radial transport into local parallel transport

If curvature annihilates a radially parallel field then its
covariant derivative on any constant coordinate field has radial
degree minus one. The squared length thus vanishes identically.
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


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y


open Bundle Manifold
local notation "E" => EuclideanSpace ℝ (Fin m)

variable {x p : X} {k : ℕ} {T : CovariantTensorEvaluation m X (k+1)}

theorem connection_zero_near (D : LeviCivitaData g)
    {S : TM} (hs : SmoothField S x) (h : ∀ᶠ y in 𝓝 x, S y = 0) (a : TX x) :
    D.connection S x a = 0 := by
  apply (g.inner_isInvertible x).injective
  ext w
  obtain ⟨V,rfl,hV,_⟩ := radial_unit D w
  have he : (fun y => g.inner y (S y) (V y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    rw [hy,map_zero,zero_apply]
  have hd := inner_derivative D hs hV a
  rw [Poincare.mvfderiv_eq_of_eventuallyEq he,mvfderiv_const,zero_apply,
    h.self_of_nhds,map_zero,zero_apply,add_zero] at hd
  rw [map_zero,zero_apply]
  exact hd.symm

namespace RadialFrame

variable (F : RadialFrame D p)

theorem parallel (P : Potential D) (hc : P.Coercive)
    (hT : IsSmoothCovariantTensor T) (hs : P.Supported T)
    (hp : D.covariantTensorDerivative T = 0)
    {v : TX p} (hv : Admissible (g := g) T p v)
    (hx : x ∈ F.U) (a : TX x) : D.connection (F.field v) x a = 0 := by
  let e := trivializationAt E (TangentSpace IR) p
  let b := e.continuousLinearMapAt ℝ x a
  let A := constantCoordinateField p b
  let V := F.field v
  let Z := D.covariantDerivativeOnFields A V
  have hv' (y : X) (hy : y ∈ F.U) : SmoothField V y := F.smooth v y hy
  have hA (y : X) (hy : y ∈ F.U) : SmoothField A y := coordinate_reg hy.1 b
  have hZ (y : X) (hy : y ∈ F.U) : SmoothField Z y := connection_reg D (hA y hy) (hv' y hy)
  have hr (y : X) (hy : y ∈ F.U) : D.connection Z y (radial p y) = - Z y := by
    have hra := radial_reg hy.1
    have h₀ : D.connection (D.covariantDerivativeOnFields (radial p) V) y (A y) = 0 := by
      apply connection_zero_near D (connection_reg D hra (hv' y hy))
      filter_upwards [F.isOpen.mem_nhds hy] with z hz
      exact F.along v z hz
    have hflat := admissible_flat P hc hT hs hp ((F.admissible hy hT hp v).mpr hv)
      (radial p y) (A y)
    change D.curvature y (radial p y) (A y) (V y) = 0 at hflat
    rw [←curv_fields D hra (hA y hy) (hv' y hy)] at hflat
    change D.connection Z y (radial p y) -
      D.connection (D.covariantDerivativeOnFields (radial p) V) y (A y) -
      D.connection V y (VectorField.mlieBracket IR (radial p) A y) = 0 at hflat
    rw [h₀,sub_zero,show VectorField.mlieBracket IR (radial p) A y = -A y from
      radial_bracket hy.1 b,map_neg] at hflat
    exact sub_eq_zero.mp hflat
  let q := fun y => g.inner y (Z y) (Z y)
  have hq (y : X) (hy : y ∈ F.U) : ContMDiffAt IR R ∞ q y :=
    Filter.Eventually.self_of_nhds (inner_reg g (hZ y hy) (hZ y hy))
  have he (y : X) (hy : y ∈ F.U) :
      mvfderiv IR q y (radial p y) = -((2:ℕ):ℝ) * q y := by
    unfold q
    rw [inner_derivative D (hZ y hy) (hZ y hy),hr y hy,map_neg,neg_apply,map_neg]
    norm_num
    ring
  have hzero := radial_scalar 2 F.dom hq he hx
  norm_num at hzero
  have hzx : Z x = 0 := by
    by_contra hn
    exact (g.pos x _ hn).ne' hzero
  change D.connection V x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x a)) = 0 at hzx
  rwa [e.symmL_continuousLinearMapAt (mem_tangentTrivialization_of_mem_extChartAt hx.1)] at hzx

end RadialFrame

end KahlerRigidity.ExtremalSplit
