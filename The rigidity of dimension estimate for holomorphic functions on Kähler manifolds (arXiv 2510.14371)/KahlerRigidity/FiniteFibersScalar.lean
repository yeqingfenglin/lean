import KahlerRigidity.FiniteFibersHolomorphic
import KahlerRigidity.ChengYauMetric

/-!
# Scalar projections of the joint image in arbitrary dimension

A harmonic function with one-sided sublinear growth is constant by
Cheng–Yau. Apply this to the negative logarithm of a zero-free growth
function. Every nonconstant polynomial-growth function therefore takes
every complex value. In particular, the joint image meets every nonempty
principal hypersurface in its affine model.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Set Filter Real
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f : X → ℂ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)

omit [ChartedSpace (Fin n → ℂ) X] [IsManifold Iₙ 1 X] in
theorem harmonic_constant_of_lower_bound (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    {u : X → ℝ} (hu : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ u) (hΔ : ∀ z, D.laplacian u z = 0)
    {M : ℝ → ℝ} (hsub : Tendsto (fun R => M R / R) atTop (𝓝 0))
    (hb : ∀ᶠ R in atTop, ∀ w, dist p w < R → 0 < M R + u w)
    (x y : X) : u x = u y := by
  refine Poincare.Manifold.eq_of_mvfderiv_eq_zero (hu.mdifferentiable (by simp)) ?_ x y
  intro z v
  have ht : Tendsto (fun R => 2 * ChengYau.positiveConstant m * (M R / R + u z / R))
      atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => u z / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero,mul_zero] using (hsub.add h).const_mul (2 * ChengYau.positiveConstant m)
  have hz : g.tangentNorm z (D.gradient u z) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [hb,eventually_gt_atTop 0,eventually_ge_atTop (2 * dist p z)] with R h hR hp
    have hgrad := ChengYau.gradient_le D hm hc hr (p := p) (x := z) (half_pos hR)
      (u := fun w => M R + u w) (contMDiffOn_const.add hu.contMDiffOn)
      (fun w _ => (D.laplacian_const_add_at (hu w) _).trans (hΔ w))
      (fun w hw => h w (by rw [hd]; linarith)) (by rw [← hd]; linarith)
    rw [D.gradient_const_add_at ((hu z).mdifferentiableAt (by simp))] at hgrad
    exact hgrad.trans_eq (by field_simp)
  have h := (D.abs_mvfderiv_le_gradient_norm u z v).trans
    (mul_nonpos_of_nonpos_of_nonneg hz (Real.sqrt_nonneg _))
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

omit [ConnectedSpace X] in
theorem negative_log_harmonic (ha : K.AtlasCompatible n)
    (hf : MDifferentiable Iₙ 𝓘(ℂ, ℂ) f) {x : X} (hn : f x ≠ 0) :
    ContMDiffAt Iᵣ 𝓘(ℝ, ℝ) ∞ (fun z => -log ‖f z‖) x ∧
      D.laplacian (fun z => -log ‖f z‖) x = 0 := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  obtain ⟨hu,hv⟩ := smooth_parts hs
  let W := fun z => (f z).re * (f z).re + (f z).im * (f z).im
  have hW (z : X) : W z = ‖f z‖^2 := Complex.normSq_eq_norm_sq _
  have hp : 0 < W x := by rw [hW]; exact pow_pos (norm_pos_iff.mpr hn) _
  have hsm : ContMDiff Iᵣ 𝓘(ℝ, ℝ) ∞ W := (hu.mul hu).add (hv.mul hv)
  have hw : ContMDiffAt Iᵣ 𝓘(ℝ, ℝ) ∞ (log ∘ W) x :=
    (contDiffAt_log.mpr hp.ne').comp_contMDiffAt (hsm x)
  have hΔ := K.laplacian_zero_of_pair hw (K.log_pair hu hv (K.isCR_of_mvfderiv hs hl) hp)
  have he : (fun z => -log ‖f z‖) = (fun z => (-1/2) * (log ∘ W) z) := by
    funext z
    rw [Function.comp_apply,hW,log_pow]
    push_cast
    ring
  rw [he]
  exact ⟨contMDiffAt_const.mul hw,by rw [D.laplacian_const_mul,hΔ,mul_zero]⟩

theorem growth_no_zero_constant (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    (hf : f ∈ O n p d) (hn : ∀ x, f x ≠ 0) (x y : X) : f x = f y := by
  have hs : MDifferentiable Iₙ 𝓘(ℂ, ℂ) f := hf.1
  obtain ⟨C,hC,hb⟩ := (mem_growthSpace.mp hf).2
  have hcp : 0 < C := (norm_pos_iff.mpr (hn p)).trans_le (by simpa using hb p)
  let M (R : ℝ) := log C + d * log 2 + 1 + d * log R
  let u (w : X) := -log ‖f w‖
  have hsub : Tendsto (fun R => M R / R) atTop (𝓝 0) := by
    have h : Tendsto (fun R : ℝ => (log C + d * log 2 + 1) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [M,add_div,mul_div_assoc,id_eq,mul_zero,add_zero] using
      h.add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (d : ℝ))
  have hl : ∀ᶠ R in atTop, ∀ w, dist p w < R → 0 < M R + u w := by
    filter_upwards [eventually_gt_atTop 1] with R hR w hw
    have hp : 0 < R := by linarith
    have h := (hb w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 1 + dist p w ≤ 2 * R by linarith) d) hC)
    have hlog := log_le_log (norm_pos_iff.mpr (hn w)) h
    rw [log_mul hcp.ne' (by positivity),log_pow,log_mul (by norm_num) hp.ne'] at hlog
    unfold u M
    linarith
  have he := harmonic_constant_of_lower_bound D hm hc hd hr
    (u := u) (fun w => (K.negative_log_harmonic ha hs (hn w)).1)
    (fun w => (K.negative_log_harmonic ha hs (hn w)).2) hsub hl
  have hmax : IsMaxOn (norm ∘ f) univ y := by
    intro w _
    exact le_of_eq (log_injOn_pos (norm_pos_iff.mpr (hn w))
      (norm_pos_iff.mpr (hn y)) (neg_injective (he w y)))
  exact hs.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm
    isPreconnected_univ isOpen_univ (mem_univ y) hmax (mem_univ x)

theorem polynomial_growth_surjective (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    (hf : f ∈ O n p d) (hne : ∃ x y, f x ≠ f y) : Function.Surjective f := by
  intro a
  by_contra! hn
  have hs : (fun x => f x - a) ∈ O n p d := by
    refine (O n p d).sub_mem hf (show (fun _ => a) ∈ O n p d from
      mem_growthSpace.mpr ⟨mdifferentiable_const, ‖a‖, norm_nonneg _,fun x => ?_⟩)
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))
  obtain ⟨x,y,hxy⟩ := hne
  exact hxy (sub_left_inj.mp (K.growth_no_zero_constant ha hm hc hd hr hs
    (fun w => sub_ne_zero.mpr (hn w)) x y))

open MvPolynomial

/-- Scalar projection by any polynomial has exactly the same image on
the manifold as on the entire Zariski closure of the joint coordinates. -/
theorem affine_polynomial_range (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    (B : GrowthFieldGenerators n d p) (P : MvPolynomial (Fin n ⊕ Fin B.k) ℂ) :
    range (fun x => eval (B.values x) P) =
    range (fun a : B.affine => eval (Sum.elim a.val.1 a.val.2) P) := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨B.graphMap x,B.graphMap_mem_affine x⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    by_cases h : ∃ x y, eval (B.values x) P ≠ eval (B.values y) P
    · obtain ⟨l,hl⟩ := B.growth_of_joint P
      exact K.polynomial_growth_surjective ha hm hc hd hr hl h _
    · push Not at h
      have he : ∀ x, eval (B.values x) (P-C (eval (B.values p) P)) = 0 :=
        fun x => by rw [map_sub,eval_C,h x p,sub_self]
      have h' := (B.mem_affine _).mp a.2 _ he
      rw [map_sub,eval_C,sub_eq_zero] at h'
      exact ⟨p,h'.symm⟩

theorem meets_hypersurface (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    (B : GrowthFieldGenerators n d p) (P : MvPolynomial (Fin n ⊕ Fin B.k) ℂ)
    (a : B.affine) (ha' : eval (Sum.elim a.val.1 a.val.2) P = 0) :
    ∃ x, eval (B.values x) P = 0 := by
  change 0 ∈ range (fun x => eval (B.values x) P)
  rw [K.affine_polynomial_range ha hm hc hd hr B P]
  exact ⟨a,ha'⟩

theorem base_polynomial_range (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hr : ∀ z (v : TangentSpace Iᵣ z), 0 ≤ D.ricci z v v)
    (B : GrowthFieldGenerators n d p) (P : MvPolynomial (Fin n) ℂ) :
    range (fun x => eval (B.f x) P) = range (fun z => eval z P) := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨B.f x,rfl⟩
  · rintro ⟨z,rfl⟩
    by_cases h : ∃ x y, eval (B.f x) P ≠ eval (B.f y) P
    · let Q : restrictTotalDegree (Fin n) ℂ P.totalDegree :=
        ⟨P,(mem_restrictTotalDegree ..).mpr le_rfl⟩
      exact K.polynomial_growth_surjective ha hm hc hd hr
        (polynomial_growth B.coordinates Q) h _
    · push Not at h
      have he : P-C (eval (B.f p) P) = 0 := by
        by_contra hn
        obtain ⟨x,hx,_⟩ := (dense_nonzero_polynomial
          (differentiable_of_coordinates B.coordinates) B.regular hn).2.inter_nhds_nonempty
          (univ_mem : (univ : Set X) ∈ 𝓝 p)
        exact hx (by rw [map_sub,eval_C,h x p,sub_self])
      have h' := congrArg (eval z) he
      rw [map_sub,eval_C,map_zero,sub_eq_zero] at h'
      exact ⟨p,h'.symm⟩

end KahlerRigidity.Liu.ParallelComplexStructure
