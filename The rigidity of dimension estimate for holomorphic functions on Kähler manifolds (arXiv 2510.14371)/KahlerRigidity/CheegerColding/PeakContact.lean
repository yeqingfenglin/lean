import KahlerRigidity.CheegerColding.PeakRadial

/-! # Exclusion of an interior contact by testing on a single complex line -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Real PoincareMT Metric
open scoped Topology ContDiff Manifold Bundle

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n d : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- Below the critical radius an upper support for distance gives a
lower support for the radial correction. -/
private theorem profile_le {a r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : a*t < 1) :
    a*t - log t ≤ a*r - log r := by
  have h : 0 < t := hr.trans_le hrt
  have hlog := log_le_sub_one_of_pos (div_pos hr h)
  rw [log_div hr.ne' h.ne'] at hlog
  have hb : a*(t-r) ≤ 1-r/t := by
    rw [show 1-r/t = (t-r)/t by field_simp, le_div_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr hrt)]
  linarith

private theorem local_log_extension {u : X → ℝ} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hu : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U) (hp : 0 < u x) :
    ∃ L : X → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ L ∧ L =ᶠ[𝓝 x] log ∘ u := by
  have h : IsOpen (U ∩ u ⁻¹' Set.Ioi 0) :=
    hu.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  apply Poincare.Manifold.exists_contMDiff_eq_near h _ (show x ∈ U ∩ u ⁻¹' Set.Ioi 0 from ⟨hx,hp⟩)
  intro y hy
  exact ((contDiffAt_log.mpr (show 0 < u y from hy.2).ne').comp_contMDiffAt
    (hu.contMDiffAt (hU.mem_nhds hy.1))).contMDiffWithinAt

private theorem trace_test {u F ρ : X → ℝ} {x : X} {U W : Set X} {a τ : ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hp : 0 < u x)
    (hU : IsOpen U) (hx : x ∈ U) (hρ : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U)
    (hr : 0 < ρ x) (hW : IsOpen W) (hw : x ∈ W)
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F W)
    (hm : IsLocalMax (fun y => log (u y) + (-τ) * F y + a * ρ y + (-1) * log (ρ y)) x)
    (v : TangentSpace (𝓡 n) x) :
    D.hessian (log ∘ u) x v v + (-τ) * D.hessian F x v v +
      a * D.hessian ρ x v v + (-1) * D.hessian (log ∘ ρ) x v v ≤ 0 := by
  obtain ⟨L,hL,el⟩ := local_log_extension isOpen_univ (Set.mem_univ x) hu.contMDiffOn hp
  obtain ⟨P,hP,ep⟩ := local_log_extension hU hx hρ hr
  obtain ⟨G,hG,eg⟩ := Poincare.Manifold.exists_contMDiff_eq_near hW hF hw
  obtain ⟨T,hT,et⟩ := Poincare.Manifold.exists_contMDiff_eq_near hU hρ hx
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-τ)*G y) := contMDiff_const.mul hG
  have ht : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => a*T y) := contMDiff_const.mul hT
  have hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-1)*P y) := contMDiff_const.mul hP
  have hmax : IsLocalMax (fun y => L y + (-τ) * G y + a*T y + (-1)*P y) x := by
    filter_upwards [el,eg,et,ep,hm] with y h₁ h₂ h₃ h₄ hy
    rw [h₁,h₂,h₃,h₄,el.self_of_nhds,eg.self_of_nhds,et.self_of_nhds,ep.self_of_nhds]
    exact hy
  have h := D.hessian_nonpos_of_isLocalMax (((hL.add hg).add ht).add hq) hmax v
  simp only [Pi.add_def] at h
  rw [D.hessian_add (f := fun y => L y + -τ * G y + a * T y) ((hL.add hg).add ht) hq,
    D.hessian_add (f := fun y => L y + -τ * G y) (hL.add hg) ht,
    D.hessian_add hL hg, D.hessian_const_mul, D.hessian_const_mul, D.hessian_const_mul,
    D.hessian_eq_of_eventuallyEq el, D.hessian_eq_of_eventuallyEq eg,
    D.hessian_eq_of_eventuallyEq et, D.hessian_eq_of_eventuallyEq ep] at h
  exact h

set_option maxHeartbeats 1100000 in
/-- The radial support dominates the contribution of the Gaussian weight
in the radial complex plane. No smoothness of either distance is needed. -/
theorem no_peak_contact [ConnectedSpace X]
    (hb : K.NonnegativeBisectional) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {f : X → ℂ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hl : ∀ y w, mvfderiv (𝓡 n) f y (K.J y w) = Complex.I * mvfderiv (𝓡 n) f y w)
    {p q x : X} {a τ : ℝ} (ha : 0 < a) (ht : 0 < τ) (he : a^2 = 16*τ)
    (hx : f x ≠ 0) (hr : 0 < dist q x) (hs : a * dist q x < 1)
    {W : Set X} {F : X → ℝ} (hW : IsOpen W) (hw : x ∈ W)
    (hF : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ F W) (hval : F x = dist p x ^ 2)
    (hmaj : ∀ y ∈ W, dist p y ^ 2 ≤ F y)
    (htrace : ∀ v, D.hessian F x v v + D.hessian F x (K.J x v) (K.J x v) ≤ 8 * g.inner x v v) :
    ¬ IsLocalMax (fun y => log (‖f y‖^2) + (-τ) * dist p y ^ 2 +
      a * dist q y - log (dist q y)) x := by
  intro hm
  have hsec := K.radialParallelNonneg_iff.mpr (fun y v _ => K.sectional_nonneg hb y v)
  obtain ⟨U,ρ,V,hU,hu,hρ,hxρ,hup,hgain⟩ :=
    peak_radial_support K hsec hc q x (dist_pos.mp hr) ha he
      (hr.trans_eq (hd q x)) (by rwa [← hd])
  rw [← hd] at hxρ
  let u := fun y => (f y).re
  let v := fun y => (f y).im
  let H := fun y => u y * u y + v y * v y
  have hH (y : X) : H y = ‖f y‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hp : 0 < H x := by rw [hH]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  obtain ⟨h₁,h₂⟩ := smooth_parts_on (U := Set.univ) hf.contMDiffOn
  have hcr := K.isCR_of_mvfderiv_on isOpen_univ hf.contMDiffOn (fun y _ => hl y)
  have hzero := K.log_pair_on isOpen_univ h₁ h₂ hcr (Set.mem_univ x) hp V
  change D.hessian (log ∘ H) x V V + D.hessian (log ∘ H) x (K.J x V) (K.J x V) = 0 at hzero
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H :=
    contMDiffOn_univ.mp ((h₁.mul h₁).add (h₂.mul h₂))
  have hdq : ContinuousAt (fun z => dist q z) x := continuousAt_const.dist continuousAt_id
  have har : ContinuousAt (fun y => a * ρ y) x :=
    continuousAt_const.mul (hρ.contMDiffAt (hU.mem_nhds hu)).continuousAt
  have hm' : IsLocalMax (fun y => log (H y) + (-τ) * F y + a * ρ y + (-1) * log (ρ y)) x := by
    filter_upwards [hm,hU.mem_nhds hu,hW.mem_nhds hw,hdq.eventually (lt_mem_nhds hr),
      har.eventually (gt_mem_nhds (show a * ρ x < 1 by rwa [hxρ]))] with y hy hyU hyW hyq hyt
    rw [hH,hH,hxρ,hval]
    have hprof := profile_le (show 0 < dist q y from hyq) ((hd q y).trans_le (hup y hyU)) hyt
    change log (‖f y‖^2) + -τ * dist p y ^ 2 + a * dist q y - log (dist q y) ≤
      log (‖f x‖^2) + -τ * dist p x ^ 2 + a * dist q x - log (dist q x) at hy
    linarith only [hy,hprof,mul_le_mul_of_nonneg_left (hmaj y hyW) ht.le]
  have hh := trace_test (D := D) hsm hp hU hu hρ (hxρ.symm ▸ hr) hW hw hF hm'
  linarith only [hh V, hh (K.J x V), hzero, hgain, mul_le_mul_of_nonneg_left (htrace V) ht.le]

end KahlerRigidity.Liu.ParallelComplexStructure
