import LiuUniformization.Division

/-!
# Growth of limits from one expanding scale

This is the doubling argument in the first case of Claim 6.2. The input
functions are only holomorphic on expanding balls. A single outer ratio
for each function controls the order of the locally uniform limit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
open Real PoincareMT Metric Filter
open scoped Topology Manifold ContDiff Bundle

namespace KahlerRigidity.Liu

variable {X : Type*} [MetricSpace X] {p : X} {f : X → ℂ}

/-- Only eventual continuity on each fixed ball is needed. -/
theorem maxModulus_tendsto_on [ProperSpace X] {F : ℕ → X → ℂ}
    {r : ℝ} (hr : 0 < r) (hf : Continuous f)
    (hc : ∀ᶠ i in atTop, ContinuousOn (F i) (closedBall p r))
    (hl : TendstoUniformlyOn F f atTop (closedBall p r)) :
    Tendsto (fun i => maxModulus p (F i) r) atTop (𝓝 (maxModulus p f r)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hc,Metric.tendstoUniformlyOn_iff.mp hl ε hε] with i hci hi
  have he (x : X) (hx : dist p x ≤ r) : |‖f x‖ - ‖F i x‖| < ε := by
    have h := hi x (mem_closedBall.mpr ((dist_comm _ _).trans_le hx))
    exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) (by rwa [← dist_eq_norm])
  obtain ⟨⟨x,hx,ex⟩,hx'⟩ := maxModulus_spec p hf hr
  obtain ⟨⟨y,hy,ey⟩,hy'⟩ := maxModulus_spec_on p hci hr
  rw [Real.dist_eq,abs_lt]
  have h₁ := (abs_lt.mp (he x hx)).2
  have h₂ := (abs_lt.mp (he y hy)).1
  constructor <;> linarith only [h₁,h₂,hx' y hy,hy' x hx,ex,ey]

/-- Local form of ratio monotonicity. Both interpolations have the
same outer radius, and positivity is required only on the inner ball. -/
theorem local_doubling_le [ProperSpace X] {r R : ℝ}
    (hr : 0 < r) (hle : r ≤ R) (ht : IncreasingComparison p f (2*R))
    (hc : ContinuousOn f (closedBall p (2*R))) (hm : 0 < maxModulus p f r) :
    maxModulus p f (2*r) / maxModulus p f r ≤
      maxModulus p f (2*R) / maxModulus p f R := by
  have hR := hr.trans_le hle
  have hrr : r < 2*r := by linarith
  have hRR : R < 2*R := by linarith
  have htop := hle.trans_lt hRR
  have ha : 2*r ≤ 2*R := by linarith
  have h₁ := log_maxModulus_on ht hc hm hr hrr.le ha htop
  have h₂ := log_maxModulus_on ht hc hm hr hle hRR.le htop
  have hpos := sub_pos.mpr (Real.log_lt_log hr htop)
  rw [le_div_iff₀ hpos] at h₁ h₂
  have pos (s : ℝ) (hs : r ≤ s) (hS : s ≤ 2*R) : 0 < maxModulus p f s := by
    obtain ⟨x,hx,he⟩ := (maxModulus_spec_on p
      (hc.mono (closedBall_subset_closedBall htop.le)) hr).1
    exact hm.trans_le (he.trans_le ((maxModulus_spec_on p
      (hc.mono (closedBall_subset_closedBall hS)) (hr.trans_le hs)).2 x (hx.trans hs)))
  have hms := pos R hle hRR.le
  have hma := pos (2*r) hrr.le ha
  have hmb := pos (2*R) htop.le le_rfl
  rw [← Real.log_le_log_iff (div_pos hma hm) (div_pos hmb hms),
    Real.log_div hma.ne' hm.ne', Real.log_div hmb.ne' hms.ne']
  apply le_of_mul_le_mul_right _ hpos
  rw [Real.log_mul two_ne_zero hR.ne', Real.log_mul two_ne_zero hr.ne'] at h₁
  rw [Real.log_mul two_ne_zero hR.ne'] at h₂ ⊢
  linarith only [h₁,h₂]

namespace ParallelComplexStructure

variable {m n : ℕ} [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {G : RiemannianMetric (m+1) X} {D : LeviCivitaData G} (K : ParallelComplexStructure D)

/-- A growth bound on the limit from the doubling ratios at infinity.
There is no polynomial growth assumption on the limit. -/
theorem exponent_of_local_doubling
    (ha : K.AtlasCompatible n) (hc : MetricComplete G)
    (hd : ∀ x y, dist x y = (G.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {F : ℕ → X → ℂ} {R T b : ℕ → ℝ} {d : ℝ} (hd' : 0 ≤ d)
    (hR : Tendsto R atTop atTop) (hT : ∀ᶠ i in atTop, 2 * R i < T i)
    (hF : ∀ᶠ i in atTop, MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (F i) (ball p (T i)))
    (hf : f ∈ holomorphicAlgebra n)
    (hl : TendstoLocallyUniformly F f atTop)
    (hlim : Tendsto b atTop (𝓝 ((2:ℝ) ^ d)))
    (hbound : ∀ᶠ i in atTop, maxModulus p (F i) (2 * R i) / maxModulus p (F i) (R i) ≤ b i) :
    d ∈ exponents p f := by
  let _ : ProperSpace X := proper_of_complete hc hd
  by_cases hn : f = 0
  · exact ⟨hd',0,le_rfl,fun x => by simp [hn]⟩
  have hsec := fun x u (_ : u ≠ 0) => K.sectional_nonneg hb x u
  have ht := K.threeCircle ha hc hd hsec p
  have hcf := MDifferentiable.continuous hf
  have hmax (r : ℝ) (hr : 0 < r) :
      Tendsto (fun i => maxModulus p (F i) r) atTop (𝓝 (maxModulus p f r)) := by
    refine maxModulus_tendsto_on hr hcf ?_
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hl _ (isCompact_closedBall p r))
    filter_upwards [hR.eventually (eventually_ge_atTop r),hT,hF] with i hi hi' hfi
    exact hfi.continuousOn.mono (closedBall_subset_ball (by linarith))
  have hratio (r : ℝ) (hr : 0 < r) :
      maxModulus p f (2*r) / maxModulus p f r ≤ (2:ℝ) ^ d := by
    have hm := maxModulus_pos ht hf hcf hn hr
    refine le_of_tendsto_of_tendsto ((hmax _ (show 0 < 2*r by positivity)).div (hmax r hr)
      hm.ne') hlim ?_
    filter_upwards [hR.eventually (eventually_ge_atTop r),hT,hF,hbound,
      (hmax r hr).eventually (lt_mem_nhds hm)] with i hi hi' hfi hbi hmi
    obtain ⟨hu,hl'⟩ := K.smooth_and_linear_on ha isOpen_ball hfi
    have hs := K.strictTestOn hc hd hsec isOpen_ball hu hl' p
    have hsub := closedBall_subset_ball (x := p) hi'
    exact (local_doubling_le hr hi (annulus_pos_on isOpen_ball hsub hfi.continuousOn hs)
      (hfi.continuousOn.mono hsub) hmi).trans hbi
  have h := exponent_of_growth_ratio_le ht hf hcf hn one_lt_two hratio
  rwa [Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at h

/-- The second case in Claim 6.2. Pass the local Leibniz identities to
the limit and cancel the exact degree of the auxiliary function. This
requires the holomorphic limit of the derivatives, including at zeros. -/
theorem exponent_of_leibniz_limit
    (ha : K.AtlasCompatible n) (hc : MetricComplete G)
    (hd : ∀ x y, dist x y = (G.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (hm : 0 < m) {g μ u v : X → ℂ} {d : ℝ}
    (hf : d ∈ exponents p f) (hμ : μ ∈ holomorphicAlgebra n)
    (hg : g ∈ holomorphicAlgebra n) (hn : g ≠ 0) (hpg : (exponents p g).Nonempty)
    (hu : sInf (exponents p g) ∈ exponents p u)
    (hv : d + sInf (exponents p g) ∈ exponents p v)
    {A B C H : ℕ → X → ℂ}
    (hA : ∀ x, Tendsto (fun i => A i x) atTop (𝓝 (μ x)))
    (hB : ∀ x, Tendsto (fun i => B i x) atTop (𝓝 (g x)))
    (hC : ∀ x, Tendsto (fun i => C i x) atTop (𝓝 (u x)))
    (hH : ∀ x, Tendsto (fun i => H i x) atTop (𝓝 (v x)))
    (hleib : ∀ x, ∀ᶠ i in atTop, A i x * B i x = H i x - f x * C i x) :
    d ∈ exponents p μ := by
  have he : μ * g = v - f * u := by
    funext x
    exact tendsto_nhds_unique (((hA x).mul (hB x)).congr' (hleib x))
      ((hH x).sub ((hC x).const_mul (f x)))
  apply K.quotient_degree ha hc hd hb hm hμ hg hn hpg hf.1
  rw [he]
  obtain ⟨h,M,hM,hmv⟩ := hv
  obtain ⟨_,N,hN,hmu⟩ := exponent_mul hf hu
  refine ⟨h,M+N,add_nonneg hM hN,fun x => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hmv x) (hmu x))

end ParallelComplexStructure
end KahlerRigidity.Liu
