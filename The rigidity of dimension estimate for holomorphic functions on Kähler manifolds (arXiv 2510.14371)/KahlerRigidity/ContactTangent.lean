import KahlerRigidity.ContactTangentLimit
import KahlerRigidity.ContactTangentInjectivity
import KahlerRigidity.ContactBianchiNull

/-!
# From bisectional nullity at contact points to flat curvature

At the first rigidity threshold the jet count supplies a limiting maximizing
direction outside each prescribed proper chart subspace. Every such
direction lies in the kernel of every semipositive bisectional form.
The chart differential is bijective, so polarization forces the full
curvature tensor to vanish.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter PoincareMT PoincareMT.RiemannianMetric PoincareMT.CoordinateExponential
open scoped Manifold ContDiff Topology Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "T" => TangentSpace (𝓡 m)
local notation "I₀" => 𝓡 m
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Cₙ" => (Fin n → ℂ)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

open private vanishing_linear_coeff from KahlerRigidity.ContactBianchiNull

/-- A null vector of the holomorphic bisectional form belongs to its
bilinear kernel. -/
theorem contact_null_mixed (hb : K.NonnegativeBisectional) (x : X)
    {u w : T x} (hu : D.curvatureTensor x u (K.J x u) w (K.J x w) = 0) (v : T x) :
    D.curvatureTensor x u (K.J x v) w (K.J x w) = 0 := by
  suffices h : 2 * D.curvatureTensor x u (K.J x v) w (K.J x w) = 0 by linarith
  apply vanishing_linear_coeff (b := D.curvatureTensor x v (K.J x v) w (K.J x w))
  intro t
  have h := hb x (t • u + v) w
  simp only [map_add,map_smul,D.curvatureTensor_add_first,D.curvatureTensor_add_second,
    D.curvatureTensor_smul_first,D.curvatureTensor_smul_second,hu,K.swap_J_first x v u] at h
  linarith

variable [ChartedSpace (Fin n → ℂ) X]

/-- The image in a chart of the common bisectional kernel is a complex subspace. -/
def contactKernel (ha : K.AtlasCompatible n) (hb : K.NonnegativeBisectional)
    (x : X) : Submodule ℂ Cₙ where
  carrier := (mvfderiv I₀ (chartAt Cₙ x) x) ''
    {u : T x | ∀ w, D.curvatureTensor x u (K.J x u) w (K.J x w) = 0}
  zero_mem' := by
    refine ⟨0,fun w => ?_,map_zero _⟩
    rw [map_zero,D.curvatureTensor_zero_first]
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v,fun w => ?_,map_add _ _ _⟩
    have hm := K.contact_null_mixed hb x (hu w) v
    simp only [map_add,D.curvatureTensor_add_first,D.curvatureTensor_add_second,
      hu w,hv w,K.swap_J_first x v u,hm,add_zero]
  smul_mem' := by
    rintro c _ ⟨u,hu,rfl⟩
    refine ⟨c.re • u + c.im • K.J x u,?_,?_⟩
    · intro w
      have hrot : D.curvatureTensor x (K.J x u) (K.J x (K.J x u)) w (K.J x w) = 0 := by
        rw [D.curvatureTensor_pair_swap, K.rotate_pair,D.curvatureTensor_pair_swap, hu w]
      have hm := K.contact_null_mixed hb x (hu w) (K.J x u)
      simp only [map_add,map_smul,D.curvatureTensor_add_first,D.curvatureTensor_add_second,
        D.curvatureTensor_smul_first,D.curvatureTensor_smul_second,K.swap_J_first x (K.J x u) u,
        hu w,hm,hrot,mul_zero,add_zero]
    · conv_rhs => rw [← Complex.re_add_im c,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
      rw [map_add,map_smul,map_smul,(ha x).2 u]

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}

/-- An extremal chosen to vanish on a given space of chart directions
has a maximizing sequence escaping that space. -/
theorem contact_direction_outside
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (hradius : K.ContactRadius n d)
    (q : X) (V : Submodule ℂ Cₙ) (hV : V ≠ ⊤) :
    ∃ u : T q, u ≠ 0 ∧ (∀ w, D.curvatureTensor q u (K.J q u) w (K.J q w) = 0) ∧
      mvfderiv I₀ (chartAt Cₙ q) q u ∉ V := by
  obtain ⟨f,hf,hg,ho,he,hzero⟩ :=
    K.extremal_avoiding_subspace ha hc hd hb hn hpos hsize q V hV
  obtain ⟨hC,hbd,hs⟩ := K.extremal_sphere ha hc hd hb hpos q f hf hg ho he
  obtain ⟨u,x,r,hu,hκ,hx,hr,hm,hv⟩ :=
    K.contact_tangent_of_power_bound ha hc hd hradius f.property hpos hC hbd
      (fun s h => (hs s h).2)
  refine ⟨u,hu,hκ,fun h => ?_⟩
  have hnorm := (K.coordinates ha hd q).leading_norm f ho hx hr hm
    (hv (chartAt Cₙ q) (ha q).1)
  rw [hzero _ h, norm_zero] at hnorm
  exact hC.ne hnorm

/-- The common kernel of all the bisectional forms fills the chart. -/
theorem contact_kernel_full
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (hradius : K.ContactRadius n d) (q : X) :
    K.contactKernel ha hb q = ⊤ := by
  by_contra h
  obtain ⟨u,_,hκ,hu⟩ :=
    K.contact_direction_outside ha hc hd hb hn hpos hsize hradius q _ h
  exact hu ⟨u,hκ,rfl⟩

/-- Matching real and complex dimensions follows from the threshold:
the chart differential is both submersive and injective. -/
theorem real_dimension_of_threshold
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) : m = 2*n := by
  let L : E →L[ℝ] Cₙ := mvfderiv I₀ (chartAt Cₙ p) p
  have hs := K.chart_surjective_of_threshold ha hc hd hb hn hpos hsize p
  have hi := K.injective_chart_of_surjective ha p hs
  have h := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).finrank_eq
  rw [finrank_euclideanSpace, Module.finrank_pi_fintype] at h
  simpa [Complex.finrank_real_complex,mul_comm] using h

/-- The dimension threshold and the contact estimate force full flatness. -/
theorem curvature_zero_of_contact
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (hradius : K.ContactRadius n d) :
    ∀ x (a b c e : T x), D.curvatureTensor x a b c e = 0 := by
  intro x
  have hfull := K.contact_kernel_full ha hc hd hb hn hpos hsize hradius x
  let L := mvfderiv I₀ (chartAt Cₙ x) x
  have hker (z) : z ∈ K.contactKernel ha hb x := by
    rw [hfull]
    exact Submodule.mem_top
  have hi : Function.Injective L := by
    apply K.injective_chart_of_surjective ha
    intro z
    obtain ⟨u,_,hu⟩ := hker z
    exact ⟨u,hu⟩
  apply K.curvatureTensor_zero_of_holomorphic_sectional_zero
  intro u
  obtain ⟨v,hv,h⟩ := hker (L u)
  have hvu : v = u := hi h
  subst v
  unfold LeviCivitaData.sectionalCurvature
  rw [hv u,zero_div]

end KahlerRigidity.Liu.ParallelComplexStructure
