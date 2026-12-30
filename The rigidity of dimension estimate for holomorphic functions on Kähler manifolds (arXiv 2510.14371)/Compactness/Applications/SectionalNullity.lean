import Applications.SectionalQuestions

/-!
# A dimension reduction for the questions in Section 6

With nonnegative holomorphic sectional curvature, any nonzero degree-d
leading form in the lower jet kernel attains its norm in a zero curvature
direction. Restrict to the span of these directions at one point and
count monomials there. No bisectional sign is used in this argument.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open PoincareMT Filter MvPolynomial
open scoped Topology Manifold ContDiff Bundle

namespace KahlerRigidity

/-- Homogeneous polynomials detected on an r-dimensional plane have
at most the dimension of the degree-d forms in r variables. -/
theorem homogeneous_detection_bound {E : Type*} [AddCommGroup E] [Module ℂ E]
    {d n : ℕ} (P : E →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (hp : ∀ f : E, (P f).IsHomogeneous d)
    (V : Submodule ℂ (Fin n → ℂ))
    (h : ∀ f : E, f ≠ 0 → ∃ v ∈ V, eval v (P f) ≠ 0) :
    Module.finrank ℂ E ≤ (Module.finrank ℂ V + d - 1).choose d := by
  classical
  let k := Module.finrank ℂ V
  let b := Module.finBasis ℂ V
  let L (j : Fin n) : MvPolynomial (Fin k) ℂ := ∑ i, X i * C ((b i).val j)
  have hl (j : Fin n) : (L j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ i).mul (isHomogeneous_C _ _)
  let F := (aeval L).toLinearMap.comp P
  let I := {a : Fin k →₀ ℕ // weight a = d}
  let : Finite I := (Finsupp.finite_of_degree_eq (σ := Fin k) d).to_subtype
  let := Fintype.ofFinite I
  let J : E →ₗ[ℂ] (I → ℂ) := {
    toFun := fun f a => coeff a.val (F f)
    map_add' := by intros; ext; simp [map_add]
    map_smul' := by intros; ext; simp [map_smul,coeff_smul] }
  have hi : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    obtain ⟨v,hv,hz⟩ := h f hne
    have hzero : aeval L (P f) = 0 := by
      have hh := (hp f).aeval L hl
      rw [one_mul] at hh
      ext a
      rw [coeff_zero]
      by_cases ha : weight a = d
      · exact congrFun hf ⟨a,ha⟩
      exact hh.coeff_eq_zero ha
    let y : V := ⟨v,hv⟩
    let z : Fin k → ℂ := b.repr y
    have he (j : Fin n) : eval z (L j) = v j := by
      simp only [L,map_sum,map_mul,eval_X]
      trans ∑ i, z i * ((b i).val j)
      · exact Finset.sum_congr rfl fun i _ => congrArg (z i * ·) (MvPolynomial.eval_C _)
      have he' := congrArg (fun w : V => w.val j) (b.sum_repr y)
      simpa only [Submodule.coe_sum,Fintype.sum_apply,Submodule.coe_smul,
        Pi.smul_apply,smul_eq_mul] using he'
    have hev : (eval z).comp (aeval L).toRingHom = eval v := by
      ext j <;> simp [he]
    apply hz
    rw [← hev,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hzero,map_zero]
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  unfold I at hh
  rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,
    count_homogeneous,Fintype.card_fin] at hh
  exact hh

private theorem AnalyticCoordinates.term_homogeneous_on_span {n : ℕ} {X : Type*} [MetricSpace X] {q : X}
    {A : Subalgebra ℂ (X → ℂ)} (c : AnalyticCoordinates (Fin n) A q)
    (f : A) (d : ℕ) : (c.term d f).IsHomogeneous d :=
  c.homogeneous f d

private theorem lower_jet_detection {d n : ℕ} {Z : Type*} [MetricSpace Z]
    {q : Z} {A : Subalgebra ℂ (Z → ℂ)} (c : AnalyticCoordinates (Fin n) A q)
    (ht : OrderBound q c.taylor) (V : Submodule ℂ (Fin n → ℂ))
    (h : ∀ f : A, f ≠ 0 → HasGrowth q d f.val → HasOrder c.taylor f d →
      sInf (exponents q f.val) = (d : ℝ) → ∃ v ∈ V, eval v (c.term d f) ≠ 0) :
    Module.finrank ℂ (growthSpace A q d) ≤ N₁ n (d-1) +
      (Module.finrank ℂ V + d - 1).choose d := by
  refine (ht.lowerJet_rank d).trans (Nat.add_le_add_left ?_ _)
  let U := LinearMap.ker (lowerJet c.taylor q d)
  let L : U →ₗ[ℂ] A :=
    { toFun f := ⟨f.val.val,f.val.property.1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine homogeneous_detection_bound (E:=U) (n:=n) (d:=d) ((c.term d).comp L) ?_ V ?_
  · intro f
    rw [LinearMap.comp_apply]
    exact c.term_homogeneous_on_span (L f) d
  intro f hf
  have hn : f.val ≠ 0 := fun he => hf (Subtype.ext he)
  have hn' : L f ≠ 0 := fun he => hn (Subtype.ext (congrArg (fun a : A => a.val) he))
  obtain ⟨ho,he⟩ := OrderBound.order_of_lowerJet_kernel (d:=d) (n:=n) ht hn f.property
  rw [LinearMap.comp_apply]
  exact h (L f) hn' f.val.property.2 ho he

namespace Liu.ParallelComplexStructure

open KahlerRigidity.CheegerColding

variable {m n d : ℕ} {Y : Type*} [MetricSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y]
  [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 Y]
  {g : RiemannianMetric m Y} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : Y}

local notation "T" => TangentSpace (𝓡 m)
local notation "E" => (Fin n → ℂ)

/-- The span of the zero holomorphic sectional directions in a compatible chart. -/
def sectionalNullSpan (n : ℕ) [ChartedSpace (Fin n → ℂ) Y] (q : Y) :
    Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ ((mvfderiv (𝓡 m) (chartAt (Fin n → ℂ) q) q) ''
    {u : T q | u ≠ 0 ∧ D.sectionalCurvature q u (K.J q u) = 0})

/-- Three-circle equality and the limiting tangent at a point of contact. -/
theorem peak_in_sectionalNullSpan [NoncompactSpace Y]
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (hpos : 1 ≤ d) (q : Y)
    (f : holomorphicAlgebra n (X:=Y)) (hf : f ≠ 0) (hg : HasGrowth q d f.val)
    (ho : HasOrder (K.coordinates ha hd q).taylor f d)
    (he : sInf (exponents q f.val) = (d : ℝ)) :
    ∃ v ∈ K.sectionalNullSpan n q, eval v ((K.coordinates ha hd q).term d f) ≠ 0 := by
  let _ := proper_of_complete hc hd
  have hsec := (K.sectionalLowerBound_iff 0).mp hs
  have ht := K.threeCircle ha hc hd hsec q
  have hz : f.val q = 0 := by
    obtain ⟨M,_,hM⟩ := (K.coordinates ha hd q).vanishing_bound (k:=1) f
      (fun b hb => ho.1 b (hb.trans_le hpos))
    exact norm_le_zero_iff.mp (by simpa using hM.self_of_nhds)
  have hf' : Continuous f.val := MDifferentiable.continuous
    (show MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,ℂ) f.val from f.property)
  have hne : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have hom (r : ℝ) (hr : 0 < r) :=
    extremal_maxModulus (K.coordinates ha hd q) ht f hf' hne ho
      ⟨_,hg.mem_exponents⟩ he hr
  have hM := maxModulus_pos ht f.property hf' hne zero_lt_one
  have hbd (x) : ‖f.val x‖ ≤ maxModulus q f.val 1 * dist q x ^ d := by
    rcases eq_or_ne q x with rfl|hx
    · simp [hz,zero_pow (show d ≠ 0 by omega)]
    have hdist := dist_pos.mpr hx
    exact ((maxModulus_spec q hf' hdist).2 x le_rfl).trans_eq (hom _ hdist)
  have hmax (r : ℝ) (hr : 0 < r) :
      ∃ x, dist q x = r ∧ ‖f.val x‖ = maxModulus q f.val 1 * r ^ d := by
    obtain ⟨x,hx,heq⟩ := maxModulus_sphere q f.property hr
    exact ⟨x,hx,heq.symm.trans (hom _ hr)⟩
  obtain ⟨u,x,r,hu,_,hκ,hx,hr,hm,hv⟩ :=
    K.null_tangent_of_power_bound_of_sectional ha hc hd hsec f.property hpos hM hbd hmax
  refine ⟨_,Submodule.subset_span ⟨u,⟨hu,hκ⟩,rfl⟩,?_⟩
  have hnorm := (K.coordinates ha hd q).leading_norm f ho hx hr hm (hv (chartAt E q) (ha q).1)
  intro hzero
  rw [hzero,norm_zero] at hnorm
  exact hM.ne hnorm

/-- A bound involving the actual dimension of the span at one point.
It holds for compact and noncompact manifolds. -/
theorem dimension_le_sectionalNullSpan
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (hpos : 1 ≤ d) (p q : Y) :
    Module.finrank ℂ (O n p d) ≤ N₁ n (d-1) +
      (Module.finrank ℂ (K.sectionalNullSpan n q) + d - 1).choose d := by
  by_cases hcomp : CompactSpace Y
  · let L : O n p d →ₗ[ℂ] ℂ :=
      { toFun f := f.val p
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hi : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro f he
      have hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,ℂ) f.val := f.property.1
      exact Subtype.ext (funext fun y => (hf.apply_eq_of_compactSpace y p).trans he)
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_self] at hh
    have hp : 0 < N₁ n (d-1) := Nat.choose_pos (Nat.le_add_left _ _)
    omega
  let _ := not_compactSpace_iff.mp hcomp
  have ht := K.orderBound ha hc hd ((K.sectionalLowerBound_iff 0).mp hs) q
  rw [O,growthSpace_center_eq _ p q]
  exact lower_jet_detection (K.coordinates ha hd q) ht (K.sectionalNullSpan n q)
    (K.peak_in_sectionalNullSpan ha hc hd hs hpos q)

/-- A necessary condition in Question 6.3. A proper complex span of
the zero directions at even a single point forces the dimension below
the first rigidity threshold. -/
theorem sectionalNullSpan_eq_top
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : Y) :
    K.sectionalNullSpan n q = ⊤ := by
  by_contra h
  have ht : Module.finrank ℂ (K.sectionalNullSpan n q) < n := by
    simpa [Module.finrank_pi_fintype] using Submodule.finrank_lt h
  have hb := K.dimension_le_sectionalNullSpan ha hc hd hs hpos p q
  have hi := Nat.choose_le_choose d
    (by omega : Module.finrank ℂ (K.sectionalNullSpan n q) + d - 1 ≤ n-1+d-1)
  rw [← threshold_eq hn hpos] at hsize
  unfold splitThreshold at hsize
  unfold N₁ at hb
  omega

/-- Strict positivity of the holomorphic sectional curvature in every
direction at one point removes all degree-d terms from the jet count. -/
theorem dimension_le_of_positive_sectional_point
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (hpos : 1 ≤ d)
    {q : Y} (hq : ∀ u : T q, u ≠ 0 → 0 < D.sectionalCurvature q u (K.J q u))
    (p : Y) : Module.finrank ℂ (O n p d) ≤ N₁ n (d-1) := by
  have he : K.sectionalNullSpan n q = ⊥ := by
    refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨u,⟨hu,hκ⟩,rfl⟩
    exact ((hq u hu).ne hκ.symm).elim
  have hb := K.dimension_le_sectionalNullSpan ha hc hd hs hpos p q
  rwa [he,finrank_bot,zero_add,Nat.choose_eq_zero_of_lt (by omega : d-1 < d),add_zero] at hb

/-- In the range d ≤ n the hypotheses in Questions 6.4 and 6.5 already
force a zero holomorphic sectional direction through every point. -/
theorem null_direction_of_third_threshold
    (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hs : K.SectionalLowerBound 0) (hpos : 1 ≤ d) (hdn : d ≤ n)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) (q : Y) :
    ∃ u : T q, u ≠ 0 ∧ D.sectionalCurvature q u (K.J q u) = 0 := by
  by_contra! h
  have hp (u : T q) (hu : u ≠ 0) : 0 < D.sectionalCurvature q u (K.J q u) :=
    lt_of_le_of_ne ((K.sectionalLowerBound_iff 0).mp hs q u hu) (Ne.symm (h u hu))
  have hb := K.dimension_le_of_positive_sectional_point ha hc hd hs hpos hp p
  have hle : N₁ n (d-1) ≤ N₃ n d := by
    rw [N₁,N₃,show n+(d-1)=n-1+d by omega]
    rcases hdn.eq_or_lt with rfl|hlt
    · exact (Nat.choose_symm_add (a:=d-1) (b:=d)).le
    simpa only [Nat.sub_add_cancel hpos] using Nat.choose_le_succ_of_lt_half_left
      (by omega : d-1 < (n-1+d) / 2)
  omega

end Liu.ParallelComplexStructure
end KahlerRigidity
