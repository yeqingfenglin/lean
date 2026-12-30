import KahlerRigidity.Thresholds

/-!
# Directional detection of extremal jets

At the first rigidity threshold, every proper complex subspace of the
coordinate space lies in the zero set of the leading form of some
extremal. In contrast, a limiting direction of maximum modulus for that
function has nonzero value under the same leading form.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PoincareMT Filter MvPolynomial
open scoped Topology Manifold ContDiff Bundle

namespace KahlerRigidity

namespace AnalyticCoordinates

variable {σ Y : Type*} [Fintype σ] [MetricSpace Y]
  {A : Subalgebra ℂ (Y → ℂ)} {p : Y} (c : AnalyticCoordinates σ A p)

open private eval_piece hasSeries series piece from KahlerRigidity.Taylor

private theorem leading_remainder {d : ℕ} (f : A) (ho : HasOrder c.taylor f d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 p,
      ‖f.val y - eval (c.coord y) (c.term d f)‖ ≤ M * dist p y ^ (d+1) := by
  have hzero (j : ℕ) (hj : j < d) : piece c f j = 0 := by
    ext b
    rw [coeff_zero]
    by_cases h : weight b = j
    · subst j
      exact ho.1 b hj
    exact (c.homogeneous f j).coeff_eq_zero h
  have hs (z : σ → ℂ) : (series c f).partialSum (d+1) z = eval z (c.term d f) := by
    change (∑ j ∈ Finset.range (d+1), series c f j (fun _ => z)) = eval z (piece c f d)
    rw [Finset.sum_range_succ, ← eval_piece, add_eq_right]
    apply Finset.sum_eq_zero
    intro j hj
    rw [← eval_piece, hzero j (Finset.mem_range.mp hj), map_zero]
  obtain ⟨M,hM,h⟩ := ((hasSeries c f).isBigO_sub_partialSum_pow (d+1)).exists_nonneg
  obtain ⟨K,hK,hK'⟩ := c.control
  have ht : Tendsto c.coord (𝓝 p) (𝓝 0) := by
    apply squeeze_zero_norm' hK'
    simpa using (((continuous_const (y := p)).dist continuous_id).tendsto p).const_mul K
  refine ⟨M * K ^ (d+1), by positivity, ?_⟩
  filter_upwards [c.inverse, hK', ht.eventually h.bound] with y hi hy hz
  simp only [zero_add, hs, Function.comp_apply, hi, norm_pow, norm_norm] at hz
  refine hz.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) hM

theorem leading_norm {d : ℕ} (f : A) (ho : HasOrder c.taylor f d)
    {x : ℕ → Y} {r : ℕ → ℝ} {v : σ → ℂ} {C : ℝ}
    (hx : Tendsto x atTop (𝓝 p)) (hr : Tendsto r atTop (𝓝 0))
    (hmax : ∀ i, 0 < r i ∧ dist p (x i) = r i ∧ ‖f.val (x i)‖ = C * r i ^ d)
    (hv : Tendsto (fun i => (r i : ℂ)⁻¹ • c.coord (x i)) atTop (𝓝 v)) :
    ‖eval v (c.term d f)‖ = C := by
  let w (i : ℕ) := (r i : ℂ)⁻¹ • c.coord (x i)
  obtain ⟨M,_,hM⟩ := c.leading_remainder f ho
  have hlim := ((MvPolynomial.continuous_eval (c.term d f)).continuousAt.tendsto.comp hv).norm
  refine tendsto_nhds_unique hlim ?_
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (show Tendsto (fun i => M * r i) atTop (𝓝 0) by simpa using hr.const_mul M)
  filter_upwards [hx.eventually hM] with i hi
  obtain ⟨hp,hd,he⟩ := hmax i
  have hw : (r i : ℂ) • w i = c.coord (x i) :=
    smul_inv_smul₀ (by exact_mod_cast hp.ne') _
  have hs : ‖eval (c.coord (x i)) (c.term d f)‖ = r i ^ d * ‖eval (w i) (c.term d f)‖ := by
    change ‖eval _ (piece c f d)‖ = _ * ‖eval _ (piece c f d)‖
    rw [eval_piece,eval_piece,← hw]
    rw [(series c f d).map_smul_univ (fun _ => (r i : ℂ)) (fun _ => w i)]
    simp [Real.norm_eq_abs,abs_of_pos hp]
  change dist ‖eval (w i) (c.term d f)‖ C ≤ M * r i
  apply le_of_mul_le_mul_left _ (pow_pos hp d)
  rw [dist_comm, Real.dist_eq, ← abs_of_pos (pow_pos hp d), ← abs_mul, mul_sub,
    ← hs, mul_comm _ C, ← he]
  rw [hd,pow_succ] at hi
  exact ((abs_norm_sub_norm_le _ _).trans hi).trans_eq (by rw [abs_of_pos (pow_pos hp d)]; ring)

end AnalyticCoordinates

private theorem vanishing_restriction {E : Type*} [AddCommGroup E] [Module ℂ E]
    {d n : ℕ} (P : E →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (hp : ∀ f : E, (P f).IsHomogeneous d)
    (hsize : (n-1+d-1).choose d < Module.finrank ℂ E)
    (V : Submodule ℂ (Fin n → ℂ)) (hV : V ≠ ⊤) :
    ∃ f : E, f ≠ 0 ∧ ∀ v ∈ V, eval v (P f) = 0 := by
  classical
  let k := Module.finrank ℂ V
  have hk : k < n := by
    simpa [Module.finrank_pi_fintype] using Submodule.finrank_lt hV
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
    map_smul' := by intros; ext; simp [map_smul, coeff_smul] }
  have hn : ¬ Function.Injective J := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    unfold I at hh
    rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,
      count_homogeneous,Fintype.card_fin] at hh
    exact hsize.not_ge (hh.trans (Nat.choose_le_choose d (by omega)))
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨f,hf,hne⟩ := hn
  have hzero : aeval L (P f) = 0 := by
    have hh := (hp f).aeval L hl
    rw [one_mul] at hh
    ext a
    rw [coeff_zero]
    by_cases h : weight a = d
    · exact congrFun hf ⟨a,h⟩
    exact hh.coeff_eq_zero h
  refine ⟨f,hne,fun v hv => ?_⟩
  let y : V := ⟨v,hv⟩
  let z : Fin k → ℂ := b.repr y
  have hz (j : Fin n) : eval z (L j) = v j := by
    simp only [L,map_sum,map_mul,eval_X]
    trans ∑ i, z i * ((b i).val j)
    · apply Finset.sum_congr rfl
      intro i _
      exact congrArg (z i * ·) (MvPolynomial.eval_C _)
    have h := congrArg (fun w : V => w.val j) (b.sum_repr y)
    simpa only [Submodule.coe_sum,Fintype.sum_apply,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul] using h
  have he : (eval z).comp (aeval L).toRingHom = eval v := by
    ext j <;> simp [hz]
  rw [← he,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hzero,map_zero]

private theorem AnalyticCoordinates.term_homogeneous {n : ℕ} {X : Type*} [MetricSpace X] {q : X}
    {A : Subalgebra ℂ (X → ℂ)} (c : AnalyticCoordinates (Fin n) A q)
    (f : A) (d : ℕ) : (c.term d f).IsHomogeneous d :=
  c.homogeneous f d

private theorem restrict_jet_kernel {n d : ℕ} {X : Type*} [MetricSpace X] {q : X}
    {A : Subalgebra ℂ (X → ℂ)} (c : AnalyticCoordinates (Fin n) A q)
    (ht : OrderBound q c.taylor)
    (hr : (n-1+d-1).choose d < Module.finrank ℂ (LinearMap.ker (lowerJet c.taylor q d)))
    (V : Submodule ℂ (Fin n → ℂ)) (hV : V ≠ ⊤) :
    ∃ f : A, f ≠ 0 ∧ HasGrowth q d f.val ∧
      HasOrder c.taylor f d ∧ sInf (exponents q f.val) = (d : ℝ) ∧
      ∀ v ∈ V, eval v (c.term d f) = 0 := by
  let U := LinearMap.ker (lowerJet c.taylor q d)
  let L : U →ₗ[ℂ] A := {
    toFun := fun a => ⟨a.val.val,a.val.property.1⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  obtain ⟨a,hne,hzero⟩ := vanishing_restriction (E := U) (n := n) (d := d) ((c.term d).comp L)
    (by intro a; rw [LinearMap.comp_apply]; exact c.term_homogeneous _ _) hr V hV
  have ha' : a.val ≠ 0 := fun e => hne (Subtype.ext e)
  obtain ⟨h₁,h₂⟩ := OrderBound.order_of_lowerJet_kernel (d := d) (n := n)
    ht ha' a.property
  exact ⟨L a,fun e => ha' (Subtype.ext (congrArg
    (fun f : A => f.val) e)),a.val.property.2,h₁,h₂,hzero⟩

namespace Liu.ParallelComplexStructure

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) {p : X}

/-- At the threshold of Theorem 1.6, any proper complex subspace of
the chart directions is annihilated by a nonzero extremal jet. -/
theorem extremal_avoiding_subspace (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hn : 1 ≤ n) (hpos : 1 ≤ d)
    (hsize : N₂ n d + 1 ≤ Module.finrank ℂ (O n p d))
    (q : X) (V : Submodule ℂ (Fin n → ℂ)) (hV : V ≠ ⊤) :
    ∃ f : holomorphicAlgebra n (X := X), f ≠ 0 ∧ HasGrowth q d f.val ∧
      HasOrder (K.coordinates ha hd q).taylor f d ∧ sInf (exponents q f.val) = (d : ℝ) ∧
      ∀ v ∈ V, eval v ((K.coordinates ha hd q).term d f) = 0 := by
  exact restrict_jet_kernel (K.coordinates ha hd q) (K.orderBound_complete ha hc hd hb q)
    (K.extremal_rank ha hc hd hb hn hpos hsize q) V hV

end Liu.ParallelComplexStructure

end KahlerRigidity
