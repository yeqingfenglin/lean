import KahlerRigidity.CurveUniformizationValence
import KahlerRigidity.ChengYauMetric

/-!
# Properness of scalar polynomial growth functions on Kähler curves

A single finite zero set suffices for this argument. On sufficiently remote
balls the logarithmic deficit from the three-circle upper bound is a positive
harmonic function. Cheng–Yau controls the deficit at the center by its value
at a point of maximum modulus. This gives a scale-independent lower estimate
and, in particular, properness.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set PoincareMT Metric Real
open scoped Manifold ContDiff Bundle Topology NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X]
    {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
    {q : X} {d : ℕ} {f : X → ℂ}

omit [ChartedSpace (Fin 1 → ℂ) X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 X] in
/-- Integrate the logarithmic gradient bound along a minimizing segment.
The function only needs to be positive and harmonic on the double ball. -/
theorem curve_harnack (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {x y : X} {r : ℝ} (hr : 0 < r) (hy : dist x y ≤ r) {u : X → ℝ}
    (hu : ∀ z, dist x z < 2*r → ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ u z)
    (hΔ : ∀ z, dist x z < 2*r → D.laplacian u z = 0)
    (hpos : ∀ z, dist x z < 2*r → 0 < u z) :
    u x ≤ exp (ChengYau.positiveConstant 1) * u y := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let U := {z | dist x z < 2*r}
  let V := {z | dist x z ≤ r}
  have ho : IsOpen U := isOpen_lt (continuous_const.dist continuous_id) continuous_const
  have hv : IsClosed V := isClosed_le (continuous_const.dist continuous_id) continuous_const
  obtain ⟨χ,hzero,hone,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 2) (n:=⊤) ho.isClosed_compl hv (Set.disjoint_left.mpr
      (fun _ hz h => hz ((show _ ≤ r from h).trans_lt (by linarith) : _ < 2*r)))
  let F (z : X) := χ z * log (u z)
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F := by
    intro z
    by_cases hz : z ∈ U
    · exact χ.contMDiff.contMDiffAt.mul
        ((contDiffAt_log.mpr (hpos z hz).ne').comp_contMDiffAt (hu z hz))
    · apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (show z ∈ Uᶜ from hz))] with w hw
      simp [F,hw]
  have heq (z : X) (hz : dist x z ≤ r) : F =ᶠ[𝓝 z] log ∘ u := by
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet (show z ∈ V from hz))] with w hw
    simp [F,hw]
  have hC := ChengYau.positiveConstant_pos 1
  let L : ℝ≥0 := ⟨ChengYau.positiveConstant 1 * (r⁻¹ + 0),by positivity⟩
  have hgrad (z : X) (hz : dist x z ≤ r) : g.tangentNorm z (g.gradient F z) ≤ L := by
    rw [RiemannianMetric.gradient, Poincare.mvfderiv_eq_of_eventuallyEq (heq z hz)]
    exact ChengYau.log_gradient_le D (by decide) hc le_rfl (by simpa using K.ricci_nonneg hb)
      hr (u:=u) (p:=x) (fun w hw => (hu w (by rw [hd]; exact hw)).contMDiffWithinAt)
      (fun w hw => hΔ w (by rwa [hd])) (fun w hw => hpos w (by rwa [hd]))
      (by rwa [← hd])
  have h := g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall hc hF x y (L:=L)
    (fun z hz => hgrad z (by rw [dist_comm x z,hd]; exact le_trans hz (by rwa [← hd])))
  rw [(heq y hy).self_of_nhds, (heq x (by simpa using hr.le)).self_of_nhds,
    Function.comp_apply,Function.comp_apply, ← hd, abs_sub_comm] at h
  have hle := h.trans (mul_le_mul_of_nonneg_left hy L.property)
  change _ ≤ ChengYau.positiveConstant 1 * (r⁻¹ + 0) * r at hle
  rw [add_zero,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one] at hle
  have hlog := exp_le_exp.mpr (sub_le_iff_le_add.mp ((le_abs_self _).trans hle))
  rwa [exp_log (hpos x (by rw [dist_self]; positivity)),exp_add,
    exp_log (hpos y (by linarith))] at hlog

omit [ConnectedSpace X] in
/-- Off its zeros, the logarithm of the norm is harmonic. -/
theorem log_norm_harmonic (ha : K.AtlasCompatible 1)
    (hf : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f) {x : X} (hn : f x ≠ 0)
    (A : ℝ) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => A - log ‖f z‖) x ∧
    D.laplacian (fun z => A - log ‖f z‖) x = 0 := by
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha hf
  obtain ⟨hu,hv⟩ := smooth_parts hs
  let W := fun z => (f z).re * (f z).re + (f z).im * (f z).im
  have hW (z : X) : W z = ‖f z‖^2 := Complex.normSq_eq_norm_sq _
  have hp : 0 < W x := by rw [hW]; exact pow_pos (norm_pos_iff.mpr hn) _
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ W := (hu.mul hu).add (hv.mul hv)
  have hw : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (log ∘ W) x :=
    (contDiffAt_log.mpr hp.ne').comp_contMDiffAt (hsm x)
  have hΔ := K.laplacian_zero_of_pair hw (K.log_pair hu hv (K.isCR_of_mvfderiv hs hl) hp)
  have he : (fun z => A - log ‖f z‖) = (fun z => A + (-1/2) * (log ∘ W) z) := by
    funext z
    rw [Function.comp_apply, hW, log_pow]
    push_cast
    ring
  rw [he]
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => (-1/2:ℝ) * (log ∘ W) z) x :=
    contMDiffAt_const.mul hw
  exact ⟨contMDiffAt_const.add hc,by rw [D.laplacian_const_add_at hc,
    D.laplacian_const_mul,hΔ,mul_zero]⟩

/-- After recentering the three-circle inequality, Harnack controls the
modulus on an enlarged ball by the value at its center. -/
theorem curve_bound_zero_free [NoncompactSpace X] (ha : K.AtlasCompatible 1)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O 1 q d)
    {x : X} {r : ℝ} (hr : 0 < r) (hn : ∀ z, dist x z < 2*r → f z ≠ 0)
    (z : X) (hz : dist x z ≤ 4*r) :
    ‖f z‖ ≤ exp (exp (ChengYau.positiveConstant 1) * (d * log 4 + 1)) * ‖f x‖ := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hh : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f := hf.1
  have ht := K.threeCircle ha hc hd (fun a v _ => K.sectional_nonneg hb a v) x
  rw [O, CheegerColding.growthSpace_center_eq _ q x] at hf
  let M := maxModulus x f r
  obtain ⟨⟨y,hy,he⟩,hm⟩ := maxModulus_spec x hh.continuous hr
  have hfx := norm_pos_iff.mpr (hn x (by rw [dist_self]; positivity))
  have hM : 0 < M := hfx.trans_le (hm x (by simpa using hr.le))
  let A := log M + d * log 4 + 1
  have hmax (w : X) (hw : dist x w ≤ 4*r) (hfw : f w ≠ 0) : log ‖f w‖ < A := by
    have h := ht.rescale hf hr hM hm (by norm_num : (1:ℝ) ≤ 4) (x:=w) (by linarith)
    have h' := log_le_log (norm_pos_iff.mpr hfw) h
    rw [log_mul hM.ne' (by positivity), log_pow] at h'
    exact h'.trans_lt (lt_add_one _)
  have hc' := K.curve_harnack hc hd hb hr hy (u:=fun w => A - log ‖f w‖)
    (fun w hw => (K.log_norm_harmonic ha hh (hn w hw) A).1)
    (fun w hw => (K.log_norm_harmonic ha hh (hn w hw) A).2)
    (fun w hw => sub_pos.mpr (hmax w (by linarith) (hn w hw)))
  by_cases hnz : f z = 0
  · rw [hnz,norm_zero]
    positivity
  have he' : A - log ‖f y‖ = d * log 4 + 1 := by unfold A M; rw [he]; ring
  rw [he'] at hc'
  have hlog := (hmax z hz hnz).le.trans (sub_le_iff_le_add.mp hc')
  have h := exp_le_exp.mpr hlog
  rwa [exp_log (norm_pos_iff.mpr hnz), exp_add, exp_log hfx] at h

theorem curve_unbounded (ha : K.AtlasCompatible 1)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hf : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f)
    (hne : ∃ x y, f x ≠ f y) (A : ℝ) : ∃ z, A < ‖f z‖ := by
  by_contra! h
  obtain ⟨x,y,hxy⟩ := hne
  have hg : f ∈ O 1 x 0 := mem_growthSpace.mpr
    ⟨hf,A,(norm_nonneg _).trans (h x),fun z => by simpa using h z⟩
  obtain ⟨hfin,hcard⟩ := K.curve_fiber_bound ha hc hd hb hg ⟨x,y,hxy⟩ (f x)
  exact (Nat.not_lt_of_le hcard) ((Set.ncard_pos hfin).mpr ⟨x,rfl⟩)

/-- A single nonconstant polynomial growth holomorphic function on a
complete nonnegatively curved curve is a proper map to the plane. -/
theorem curve_proper (ha : K.AtlasCompatible 1)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O 1 q d) (hne : ∃ x y, f x ≠ f y) :
    IsProperMap f := by
  have hh : MDifferentiable 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, ℂ) f := hf.1
  let _ : ProperSpace X := proper_of_complete hc hd
  let _ : NoncompactSpace X := not_compactSpace_iff.mp (by
    intro hcompact
    obtain ⟨x,y,hxy⟩ := hne
    exact hxy (hh.apply_eq_of_compactSpace x y))
  rw [isProperMap_iff_tendsto_cocompact, ← Metric.cobounded_eq_cocompact (α:=ℂ),
    ← tendsto_norm_atTop_iff_cobounded]
  refine ⟨hh.continuous, tendsto_atTop.mpr fun A => ?_⟩
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall q).mp
    (K.curve_fiber_bound ha hc hd hb hf hne 0).1.isBounded
  obtain ⟨z,hz⟩ := K.curve_unbounded ha hc hd hb hh hne
    (exp (exp (ChengYau.positiveConstant 1) * (d * log 4 + 1)) * A)
  filter_upwards [(tendsto_dist_left_cocompact_atTop q).eventually
    (eventually_gt_atTop (3 * max R (dist q z)))] with x hx
  have hx' : 3 * R < dist q x := by linarith [le_max_left R (dist q z)]
  have hzx : 3 * dist q z < dist q x := by linarith [le_max_right R (dist q z)]
  have hr : 0 < dist q x / 3 := by linarith [dist_nonneg (x:=q) (y:=z)]
  have hn (w : X) (hw : dist x w < 2 * (dist q x / 3)) : f w ≠ 0 := by
    intro he
    have ht : dist w q ≤ R := Metric.mem_closedBall.mp (hR he)
    rw [dist_comm w q] at ht
    linarith [dist_triangle q w x,dist_comm x w]
  have hbound := K.curve_bound_zero_free ha hc hd hb hf hr hn z
    (by linarith [dist_triangle x q z,dist_comm x q])
  exact le_of_lt (lt_of_mul_lt_mul_left (hz.trans_le hbound) (exp_pos _).le)

end KahlerRigidity.Liu.ParallelComplexStructure
