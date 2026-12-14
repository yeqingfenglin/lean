import KahlerRigidity.LiuApplications
import Mathlib.Topology.UniformSpace.Dini

/-!
# Growth ratios in Section 6 of Liu's uniformization theorem

We prove the doubling estimates used in Claim 6.1 of arXiv:1606.08958v2.
The scale factor can be any real number greater than one. Compactness
is applied to the parameter space of functions, independently of any
choice of a tangent cone at infinity.
-/

noncomputable section
set_option autoImplicit false

open Real Filter Set
open scoped Topology Manifold ContDiff Bundle

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X] [ProperSpace X] {p : X}
  {A : Subalgebra ℂ (X → ℂ)} {f : X → ℂ} {a : ℝ}

/-- Two applications of logarithmic interpolation show that increments
over intervals of the same logarithmic length increase with radius. -/
theorem growth_ratio_monotone (ht : ThreeCircle p A) (hf : f ∈ A)
    (hc : Continuous f) (hn : f ≠ 0) (ha : 1 < a) :
    MonotoneOn (fun r : ℝ => maxModulus p f (a*r) / maxModulus p f r) (Ioi 0) := by
  intro r hr s hs hrs
  change 0 < r at hr
  change 0 < s at hs
  have ha' := zero_lt_one.trans ha
  have hrr : r < a*r := lt_mul_of_one_lt_left hr ha
  have hss : s < a*s := lt_mul_of_one_lt_left hs ha
  have hrs' := hrs.trans_lt hss
  have h₁ := log_maxModulus ht hf hc hn hr hrr.le
    (mul_le_mul_of_nonneg_left hrs ha'.le) hrs'
  have h₂ := log_maxModulus ht hf hc hn hr hrs hss.le hrs'
  have hpos := sub_pos.mpr (Real.log_lt_log hr hrs')
  rw [le_div_iff₀ hpos] at h₁ h₂
  have hmr := maxModulus_pos ht hf hc hn hr
  have hms := maxModulus_pos ht hf hc hn hs
  have hmar := maxModulus_pos ht hf hc hn (mul_pos ha' hr)
  have hmas := maxModulus_pos ht hf hc hn (mul_pos ha' hs)
  rw [← Real.log_le_log_iff (div_pos hmar hmr) (div_pos hmas hms),
    Real.log_div hmar.ne' hmr.ne', Real.log_div hmas.ne' hms.ne']
  apply le_of_mul_le_mul_right _ hpos
  rw [Real.log_mul ha'.ne' hs.ne',Real.log_mul ha'.ne' hr.ne'] at h₁
  rw [Real.log_mul ha'.ne' hs.ne'] at h₂ ⊢
  linarith only [h₁,h₂]

/-- A global upper doubling bound controls the growth exponent. This
direction is a consequence of the secant inequality on `1, r, a*r`. -/
theorem exponent_of_growth_ratio_le (ht : ThreeCircle p A) (hf : f ∈ A)
    (hc : Continuous f) (hn : f ≠ 0) (ha : 1 < a) {b : ℝ}
    (h : ∀ r : ℝ, 0 < r → maxModulus p f (a*r) / maxModulus p f r ≤ b) :
    Real.log b / Real.log a ∈ exponents p f := by
  have ha' := zero_lt_one.trans ha
  have hla := Real.log_pos ha
  have hm := maxModulus_pos ht hf hc hn (r := 1) one_pos
  have hb : 1 ≤ b := by
    refine le_trans ?_ (h 1 one_pos)
    rw [mul_one,le_div_iff₀ hm,one_mul]
    obtain ⟨x,hx,he⟩ := (maxModulus_spec p hc one_pos).1
    exact he.trans_le ((maxModulus_spec p hc ha').2 x (hx.trans ha.le))
  refine ⟨div_nonneg (Real.log_nonneg hb) hla.le, maxModulus p f 1, hm.le, fun x => ?_⟩
  let r := 1 + dist p x
  have hr : 1 ≤ r := le_add_of_nonneg_right dist_nonneg
  have hr' := zero_lt_one.trans_le hr
  have har : r < a*r := lt_mul_of_one_lt_left hr' ha
  have hmr := maxModulus_pos ht hf hc hn hr'
  have hmar := maxModulus_pos ht hf hc hn (mul_pos ha' hr')
  have h₁ := log_maxModulus ht hf hc hn one_pos hr har.le (hr.trans_lt har)
  rw [le_div_iff₀ (sub_pos.mpr (Real.log_lt_log one_pos (hr.trans_lt har))),
    Real.log_mul ha'.ne' hr'.ne', Real.log_one] at h₁
  have h₂ := Real.log_le_log (div_pos hmar hmr) (h r hr')
  rw [Real.log_div hmar.ne' hmr.ne'] at h₂
  refine ((maxModulus_spec p hc hr').2 x (le_add_of_nonneg_left one_pos.le)).trans ?_
  change maxModulus p f r ≤ maxModulus p f 1 * r ^ (Real.log b / Real.log a)
  have hpow := Real.rpow_pos_of_pos hr' (Real.log b / Real.log a)
  rw [← Real.log_le_log_iff hmr (mul_pos hm hpow),
    Real.log_mul hm.ne' hpow.ne',Real.log_rpow hr']
  apply le_of_mul_le_mul_right _ hla
  rw [add_mul,mul_right_comm (Real.log b / Real.log a),div_mul_cancel₀ _ hla.ne']
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Real.log_nonneg hr)]

/-- The exact growth degree determines the limit of the ratios. -/
theorem growth_ratio_tendsto (ht : ThreeCircle p A) (hf : f ∈ A)
    (hc : Continuous f) (hn : f ≠ 0) (hg : (exponents p f).Nonempty) (ha : 1 < a) :
    Tendsto (fun r : ℝ => maxModulus p f (a*r) / maxModulus p f r) atTop
      (𝓝 (a ^ sInf (exponents p f))) := by
  have ha' := zero_lt_one.trans ha
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have hex : ∃ r : ℝ, 0 < r ∧ b < maxModulus p f (a*r) / maxModulus p f r := by
      by_contra! h
      have hb' : 0 < b := (div_pos (maxModulus_pos ht hf hc hn (mul_pos ha' one_pos))
        (maxModulus_pos ht hf hc hn one_pos)).trans_le (h 1 one_pos)
      have hlog := Real.log_lt_log hb' hb
      rw [Real.log_rpow ha'] at hlog
      exact ((div_lt_iff₀ (Real.log_pos ha)).mpr hlog).not_ge
        (csInf_le ⟨0,fun t h => h.1⟩ (exponent_of_growth_ratio_le ht hf hc hn ha h))
    obtain ⟨r,hr,hb'⟩ := hex
    filter_upwards [eventually_ge_atTop r] with s hs
    exact hb'.trans_le (growth_ratio_monotone ht hf hc hn ha hr (hr.trans_le hs) hs)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hh := ratio_antitone_degree ht hf hc hn hg hr (mul_pos ha' hr)
      (lt_mul_of_one_lt_left hr ha).le
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos ha' hr) _)
      (Real.rpow_pos_of_pos hr _),Real.mul_rpow ha'.le hr.le,← mul_assoc] at hh
    refine lt_of_le_of_lt ?_ hb
    rw [div_le_iff₀ (maxModulus_pos ht hf hc hn hr),mul_comm (a ^ sInf (exponents p f))]
    exact le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hr _)

section Uniform

variable {T : Type*} [TopologicalSpace T] {F : T → X → ℂ} {S : Set T} {d : ℝ}

/-- Compact families of nonzero functions of common growth degree have
uniform convergence of the growth ratios by Dini's theorem. -/
theorem growth_ratio_uniform (ht : ThreeCircle p A) (hS : IsCompact S)
    (hc : Continuous (Function.uncurry F)) (hf : ∀ u ∈ S, F u ∈ A)
    (hn : ∀ u ∈ S, F u ≠ 0) (hg : ∀ u ∈ S, (exponents p (F u)).Nonempty)
    (hd : ∀ u ∈ S, sInf (exponents p (F u)) = d) (ha : 1 < a) :
    TendstoUniformlyOn (fun r u => maxModulus p (F u) (a*r) / maxModulus p (F u) r)
      (fun _ => a ^ d) atTop S := by
  let G := fun (r : ℝ) (u : T) =>
    maxModulus p (F u) (a*(max 1 r)) / maxModulus p (F u) (max 1 r)
  have hcont (u : T) : Continuous (F u) := hc.comp (Continuous.prodMk_right u)
  have hm (r : ℝ) : Continuous (fun u => maxModulus p (F u) r) :=
    (isCompact_closedBall p r).continuous_sSup (f := fun u x => ‖F u x‖) hc.norm
  have hpos (r : ℝ) : 0 < max 1 r := one_pos.trans_le (le_max_left _ _)
  have hG : TendstoUniformlyOn G (fun _ => a ^ d) atTop S := by
    apply Monotone.tendstoUniformlyOn_of_forall_tendsto hS _ _ continuousOn_const
    · intro u hu
      have h := growth_ratio_tendsto ht (hf u hu) (hcont u) (hn u hu) (hg u hu) ha
      rw [hd u hu] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
      simp only [G,max_eq_right hr]
    · intro r
      exact (hm _).continuousOn.div (hm _).continuousOn fun u hu =>
        (maxModulus_pos ht (hf u hu) (hcont u) (hn u hu) (hpos r)).ne'
    · intro u hu r s hrs
      exact growth_ratio_monotone ht (hf u hu) (hcont u) (hn u hu) ha
        (hpos r) (hpos s) (max_le_max le_rfl hrs)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1:ℝ), Metric.tendstoUniformlyOn_iff.mp hG ε hε]
    with r hr h
  simpa only [G,max_eq_right hr] using h

/-- The uniform lower bound used in Claim 6.1, with arbitrary scale factor. -/
theorem growth_ratio_uniform_lower (ht : ThreeCircle p A) (hS : IsCompact S)
    (hc : Continuous (Function.uncurry F)) (hf : ∀ u ∈ S, F u ∈ A)
    (hn : ∀ u ∈ S, F u ≠ 0) (hg : ∀ u ∈ S, (exponents p (F u)).Nonempty)
    (hd : ∀ u ∈ S, sInf (exponents p (F u)) = d) (ha : 1 < a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ u ∈ S,
      a ^ (d-ε) < maxModulus p (F u) (a*r) / maxModulus p (F u) r := by
  have hu := growth_ratio_uniform ht hS hc hf hn hg hd ha
  have hlt := Real.rpow_lt_rpow_of_exponent_lt ha (sub_lt_self d hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (sub_pos.mpr hlt)] with r hr
  intro u h
  have hh := hr u h
  rw [Real.dist_eq] at hh
  linarith only [(le_abs_self _).trans_lt hh]

end Uniform

/-- Scaling by a nonzero constant leaves the ratios unchanged. -/
theorem maxModulus_smul (p : X) (hc : Continuous f) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    maxModulus p (c • f) r = ‖c‖ * maxModulus p f r := by
  have hc' : Continuous (c • f) := continuous_const.smul hc
  obtain ⟨⟨x,hx,he⟩,h⟩ := maxModulus_spec p hc hr
  obtain ⟨⟨y,hy,he'⟩,h'⟩ := maxModulus_spec p hc' hr
  apply le_antisymm
  · rw [he',Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg _)
  · rw [he,← norm_smul]
    exact h' x hx

/-- The estimate is uniform on the entire punctured subspace of a single
growth degree, even if the selected functions depend on the radius. -/
theorem growth_ratio_subspace_lower (ht : ThreeCircle p A)
    (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W]
    (hc : ∀ f ∈ W, Continuous f) (hf : ∀ f ∈ W, f ∈ A)
    (hg : ∀ f ∈ W, (exponents p f).Nonempty) {d : ℝ}
    (hd : ∀ f ∈ W, f ≠ 0 → sInf (exponents p f) = d)
    (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ f ∈ W, f ≠ 0 →
      a ^ (d-ε) < maxModulus p f (a*r) / maxModulus p f r := by
  let B := Module.finBasis ℂ W
  let E := Fin (Module.finrank ℂ W) → ℂ
  let F : E →ₗ[ℂ] X → ℂ := W.subtype.comp B.equivFun.symm.toLinearMap
  have hW (u : E) : F u ∈ W := (B.equivFun.symm u).property
  have hF : Continuous (Function.uncurry (F : E → X → ℂ)) := by
    have hrepr : Function.uncurry (F : E → X → ℂ) =
        fun z : E × X => ∑ i, z.1 i • (B i).val z.2 := by
      funext z
      change W.subtype (B.equivFun.symm z.1) z.2 = _
      rw [B.equivFun_symm_apply,map_sum,Finset.sum_apply]
      simp only [map_smul,Pi.smul_apply,Submodule.subtype_apply]
    rw [hrepr]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((hc _ (B i).property).comp continuous_snd)
  have hne (u : E) (hu : u ∈ Metric.sphere (0:E) 1) : F u ≠ 0 := by
    have hi : Function.Injective F := W.subtype_injective.comp B.equivFun.symm.injective
    intro h
    have hu' : u = 0 := hi (h.trans (map_zero F).symm)
    simp [hu'] at hu
  have h := growth_ratio_uniform_lower ht (isCompact_sphere (0:E) 1) hF
    (fun u _ => hf _ (hW u)) hne (fun u _ => hg _ (hW u))
    (fun u hu => hd _ (hW u) (hne u hu)) ha hε
  filter_upwards [eventually_gt_atTop (0:ℝ),h] with r hr hbound
  intro f hw hn
  let u : E := B.equivFun ⟨f,hw⟩
  have hu : F u = f := by
    change W.subtype (B.equivFun.symm (B.equivFun ⟨f,hw⟩)) = f
    rw [B.equivFun.symm_apply_apply]
    rfl
  have hu' : u ≠ 0 := fun he => hn (hu.symm.trans ((congrArg F he).trans (map_zero F)))
  let c : ℂ := (‖u‖ : ℂ)⁻¹
  have hn' := (norm_pos_iff.mpr hu').ne'
  have hc' : ‖c‖ = ‖u‖⁻¹ := by
    rw [show c = (‖u‖ : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hs : c • u ∈ Metric.sphere (0:E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,hc',inv_mul_cancel₀ hn']
  have hh := hbound _ hs
  rw [map_smul,hu,maxModulus_smul p (hc f hw) c (mul_pos (one_pos.trans ha) hr),
    maxModulus_smul p (hc f hw) c hr,mul_div_mul_left _ _ (hc'.symm ▸ inv_ne_zero hn')] at hh
  exact hh

/-- The same asymptotics hold for shrinking scales by inverting the ratio. -/
theorem growth_ratio_tendsto_of_pos (ht : ThreeCircle p A) (hf : f ∈ A)
    (hc : Continuous f) (hn : f ≠ 0) (hg : (exponents p f).Nonempty) (ha : 0 < a) :
    Tendsto (fun r : ℝ => maxModulus p f (a*r) / maxModulus p f r) atTop
      (𝓝 (a ^ sInf (exponents p f))) := by
  rcases lt_trichotomy a 1 with hlt|rfl|hgt
  · have h := (growth_ratio_tendsto ht hf hc hn hg ((one_lt_inv₀ ha).mpr hlt)).comp
      (tendsto_id.const_mul_atTop ha)
    have h' := h.inv₀ (Real.rpow_pos_of_pos (inv_pos.mpr ha) _).ne'
    simpa only [Function.comp_def,id_eq,inv_mul_cancel_left₀ ha.ne',inv_div,
      Real.inv_rpow ha.le,inv_inv] using h'
  · rw [Real.one_rpow]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [one_mul,div_self (maxModulus_pos ht hf hc hn hr).ne']
  · exact growth_ratio_tendsto ht hf hc hn hg hgt

end KahlerRigidity.Liu

open PoincareMT

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {m n k : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

/-- The exact doubling limit for an actual polynomial growth holomorphic
function in the setting of Liu's theorem. -/
theorem doubling_limit (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {f : X → ℂ} (hf : f ∈ O n p k) (hn : f ≠ 0) :
    Tendsto (fun r : ℝ => maxModulus p f (2*r) / maxModulus p f r) atTop
      (𝓝 ((2:ℝ) ^ sInf (exponents p f))) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have ht := K.threeCircle ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  exact growth_ratio_tendsto ht hf.1 (MDifferentiable.continuous hf.1) hn
    ⟨_,HasGrowth.mem_exponents hf.2⟩ one_lt_two

/-- The estimate in Claim 6.1 for an arbitrary subspace of polynomial
growth holomorphic functions with a common exact degree off zero.
Finite dimensionality follows from the geometry. -/
theorem uniform_doubling_lower (ha : K.AtlasCompatible n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {W : Submodule ℂ (X → ℂ)} (hw : W ≤ O n p k) {d ε : ℝ}
    (hdeg : ∀ f ∈ W, f ≠ 0 → sInf (exponents p f) = d) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ f ∈ W, f ≠ 0 →
      (2:ℝ) ^ (d-ε) < maxModulus p f (2*r) / maxModulus p f r := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let _ : FiniteDimensional ℂ (O n p k) :=
    K.finite_O ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p k
  let _ : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hw) (Submodule.inclusion_injective hw)
  have ht := K.threeCircle ha hc hd (fun x u _ => K.sectional_nonneg hb x u) p
  exact growth_ratio_subspace_lower ht W
    (fun _ h => MDifferentiable.continuous (hw h).1) (fun _ h => (hw h).1)
    (fun _ h => ⟨_,HasGrowth.mem_exponents (hw h).2⟩) hdeg one_lt_two hε

end KahlerRigidity.Liu.ParallelComplexStructure

