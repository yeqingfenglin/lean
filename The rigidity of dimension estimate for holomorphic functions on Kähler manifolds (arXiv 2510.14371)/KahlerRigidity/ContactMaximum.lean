import KahlerRigidity.RadialContact
import KahlerRigidity.CheegerColding.ComplexSupportPole
import KahlerRigidity.LiuCoordinates
import PoincareLib.Geometry.Riemannian.Curvature.SecondBianchi

/-!
# The maximum principle on a sharp contact set

A strict maximum relative to the contact set can be tested by ordinary
local maxima with a small positive penalty. Neither the distance nor its
contact set is required to be smooth.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure


open Metric

private theorem strict_penalty {M : Type*} [MetricSpace M] [ProperSpace M]
    {x : M} {H φ : M → ℝ} (hφ : Continuous φ)
    (hH : ∀ᶠ y in 𝓝 x, ContinuousAt H y)
    (hmax : ∀ᶠ y in 𝓝 x, H y ≤ H x ∧ (H y = H x → y ≠ x → φ y < φ x))
    {P : M × ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), P z) :
    ∃ (y : M) (a : ℝ), 0 < a ∧ P (y,a) ∧ IsLocalMax (fun z => H z + a * φ z) y := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (Filter.Eventually.and hH hmax))
  have hcont : ContinuousOn H (closedBall x r) :=
    fun _ hy => (hsub hy).2.1.continuousWithinAt
  let A := sphere x r ∩ {y | φ x ≤ φ y}
  have hA : IsCompact A :=
    (isCompact_sphere x r).inter_right (isClosed_le continuous_const hφ)
  have hAb : A ⊆ closedBall x r := inter_subset_left.trans sphere_subset_closedBall
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ y ∈ A, H y + a * φ y < H x + a * φ x := by
    rcases A.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨u,hu,hMu⟩ := hA.exists_isMaxOn h (hcont.mono hAb)
    obtain ⟨v,_,hMv⟩ := hA.exists_isMaxOn h hφ.continuousOn
    have hlt : H u < H x := by
      have h₀ := (hsub (hAb hu)).2.2
      apply lt_of_le_of_ne h₀.1
      intro he
      exact (h₀.2 he (by
        intro hux
        have hh := mem_sphere.mp hu.1
        rw [hux,dist_self] at hh
        exact hr.ne hh)).not_ge hu.2
    have he : ∀ᶠ a in 𝓝 (0 : ℝ), H u + |a| * (φ v - φ x) < H x :=
      (show ContinuousAt (fun a : ℝ => H u + |a| * (φ v - φ x)) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa using hlt))
    filter_upwards [he] with a ha
    intro y hy
    have hle := (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr hy.2)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hMv hy) _) (abs_nonneg a))
    linarith! only [show H y ≤ H u from hMu hy, hle, ha]
  obtain ⟨a,ha,hat,hh⟩ := (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds
      ((show ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ t from ht).and hev) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ t ∧ ∀ y ∈ A, H y + a * φ y < H x + a * φ x)).exists
  change 0 < a at ha
  have hx := mem_closedBall_self (x := x) hr.le
  obtain ⟨y,hy,hmy⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,hx⟩
    (f := fun z => H z + a * φ z) (hcont.add (continuousOn_const.mul hφ.continuousOn))
  have hyi : y ∈ ball x r := by
    apply lt_of_le_of_ne (mem_closedBall.mp hy)
    intro he
    have hle : φ x ≤ φ y := by
      apply (mul_le_mul_iff_of_pos_left ha).mp
      linarith! only [show H x + a * φ x ≤ H y + a * φ y from hmy hx,
        show H y ≤ H x from (hsub hy).2.2.1]
    exact (hh y ⟨mem_sphere.mpr he,hle⟩).not_ge (hmy hx)
  refine ⟨y,a,ha,hst (show (y,a) ∈ s ×ˢ t from ⟨(hsub hy).1,hat⟩),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hyi] with z hz
  exact hmy (ball_subset_closedBall hz)

variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))

private theorem continuous_hessian_line (D : LeviCivitaData g) {f : X → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {V W : TM} (x : X)
    (hV : ContMDiffAt (𝓡 n) IT ∞ (T% V) x) (hW : ContMDiffAt (𝓡 n) IT ∞ (T% W) x) :
    ContinuousAt (fun z : X × ℝ => D.hessian f z.1 (V z.1 + z.2 • W z.1)
      (V z.1 + z.2 • W z.1)) (x,0) := by
  let H (A B : TM) (z : X × ℝ) := g.inner z.1 (D.connection (D.gradient f) z.1 (A z.1)) (B z.1)
  have h (A B : TM) (hA : ContMDiffAt (𝓡 n) IT ∞ (T% A) x)
      (hB : ContMDiffAt (𝓡 n) IT ∞ (T% B) x) : ContinuousAt (H A B) (x,0) := by
    have h₁ := (D.contMDiffAt_inner_covariantDerivativeOnFields (X := A) (Y := D.gradient f)
      (Z := B) hA (D.contMDiffAt_gradient (hf x)) hB).continuousAt
    have h₂ : ContinuousAt (Prod.fst : X × ℝ → X) (x,0) := continuousAt_fst
    exact h₁.comp h₂
  have hh : ContinuousAt (fun z : X × ℝ => H V V z + z.2 * H V W z +
      z.2 * (H W V z + z.2 * H W W z)) (x,0) :=
    ((h V V hV hV).add (continuousAt_snd.mul (h V W hV hW))).add
      (continuousAt_snd.mul ((h W V hW hV).add (continuousAt_snd.mul (h W W hW hW))))
  refine hh.congr (Eventually.of_forall fun z => ?_)
  simp only [H, D.hessian_eq_inner_connection_gradient (hf z.1), map_add,
    map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem continuous_trace_penalty {F φ : X → ℝ}
    (hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (x : X) :
    ContinuousAt (fun z : X × ℝ => K.planeTrace φ z.1
      (D.gradient F z.1 + z.2 • D.gradient φ z.1)) (x,0) := by
  have hV := D.contMDiffAt_gradient (hF x)
  have hW := D.contMDiffAt_gradient (hφ x)
  have ht := (continuous_hessian_line D hφ x hV hW).add
    (continuous_hessian_line D hφ x (K.smooth _ x hV) (K.smooth _ x hW))
  simp only [planeTrace, map_add, map_smul]
  exact ht

end KahlerRigidity.Liu.ParallelComplexStructure

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

/-- A pluriharmonic lower test for the log distance, with equality at x. -/
structure LogContact (p : X) (F : X → ℝ) (x : X) : Prop where
  off : p ≠ x
  reg : SmoothGerm n F x
  touch : F x = Real.log (dist p x)
  le : ∀ᶠ y in 𝓝 x, F y ≤ Real.log (dist p y)
  trace : ∀ᶠ y in 𝓝 x, ∀ v, K.planeTrace F y v = 0

variable {K} {p x : X} {F φ : X → ℝ}

omit [ConnectedSpace X] in
theorem LogContact.nearby (h : K.LogContact p F x) :
    ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → K.LogContact p F y := by
  filter_upwards [eventually_ne_nhds h.off.symm, Filter.Eventually.eventually_nhds h.reg,
    h.le.eventually_nhds, h.trace.eventually_nhds] with y hy hr hu ht
  exact fun he => ⟨hy.symm, hr, he, hu, ht⟩

theorem LogContact.norm (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hsec : RadialParallelNonneg D K.J) :
    g.inner x (D.gradient F x) (D.gradient F x) = (dist p x ^ 2)⁻¹ := by
  refine (K.radial_contact hc hd hsec h.off h.reg ?_).1
  filter_upwards [h.le] with y hy
  rw [h.touch, sub_self]
  exact sub_nonpos.mpr hy

private theorem LogContact.strict_max (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hsec : RadialParallelNonneg D K.J) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hm : ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → y ≠ x → φ y < φ x) :
    K.planeTrace φ x (D.gradient F x) ≤ 0 := by
  let : ProperSpace X := proper_of_complete hc hd
  by_contra! hpos
  obtain ⟨G,hG,eG⟩ := h.reg.extend
  rw [← gradient_local D eG] at hpos
  let H (y : X) := G y - Real.log (dist p y)
  have hH : ∀ᶠ y in 𝓝 x, ContinuousAt H y := by
    filter_upwards [eventually_ne_nhds h.off.symm] with y hy
    exact (hG.continuous.continuousAt.sub
      ((continuousAt_const.dist continuousAt_id).log (dist_ne_zero.mpr hy.symm)))
  have hmax : ∀ᶠ y in 𝓝 x, H y ≤ H x ∧ (H y = H x → y ≠ x → φ y < φ x) := by
    filter_upwards [eG, h.le, hm] with y he hu hs
    unfold H
    rw [he, eG.self_of_nhds, h.touch, sub_self]
    exact ⟨sub_nonpos.mpr hu, fun hx => hs (sub_eq_zero.mp hx)⟩
  have he : ∀ᶠ z : X × ℝ in 𝓝 (x,(0 : ℝ)), p ≠ z.1 ∧
      (∀ v, K.planeTrace G z.1 v = 0) ∧
      0 < K.planeTrace φ z.1 (D.gradient G z.1 + z.2 • D.gradient φ z.1) := by
    have ht : ∀ᶠ y in 𝓝 x, p ≠ y ∧ ∀ v, K.planeTrace G y v = 0 := by
      filter_upwards [eventually_ne_nhds h.off.symm, h.trace, eG.eventually_nhds]
        with y hy htr he
      exact ⟨hy.symm,fun v => (K.planeTrace_local he v).trans (htr v)⟩
    have h₁ : ContinuousAt (Prod.fst : X × ℝ → X) (x,0) := continuousAt_fst
    filter_upwards [h₁.tendsto.eventually ht,
      (K.continuous_trace_penalty hG hφ x).eventually (lt_mem_nhds (by simpa using hpos))]
      with z hz hpos'
    exact ⟨hz.1,hz.2,hpos'⟩
  obtain ⟨y,a,ha,⟨hy,htr,hlt⟩,hmy⟩ := strict_penalty hφ.continuous hH hmax he
  have hA : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => a * φ y) := contMDiff_const.mul hφ
  have hreg : SmoothGerm n (fun y => G y + a * φ y) y :=
    Eventually.of_forall (fun z => (hG z).add (hA z))
  have hm' : IsLocalMax (fun z => G z + a * φ z - Real.log (dist p z)) y := by
    filter_upwards [hmy] with z hz
    unfold H at hz
    linarith only [hz]
  have hu := (K.radial_contact hc hd hsec hy hreg hm').2
  rw [D.gradient_add ((hG y).mdifferentiableAt (by simp))
    ((hA y).mdifferentiableAt (by simp)), gradient_scale] at hu
  let v := D.gradient G y + a • D.gradient φ y
  have hz := htr v
  change 0 < K.planeTrace φ y v at hlt
  change K.planeTrace (fun z => G z + a * φ z) y v ≤ 0 at hu
  unfold planeTrace at hu hz hlt
  simp only [D.hessian_add hG hA, D.hessian_const_mul] at hu
  linarith only [hu, hz, mul_pos ha hlt]

/-- Maximum principle intrinsic to the contact set. The bound on φ is
assumed only where the two functions agree. -/
theorem LogContact.max (h : K.LogContact p F x)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hsec : RadialParallelNonneg D K.J) (hφ : SmoothGerm n φ x)
    (hm : ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → φ y ≤ φ x) :
    K.planeTrace φ x (D.gradient F x) ≤ 0 := by
  obtain ⟨G,hG,eG⟩ := hφ.extend
  obtain ⟨s,Q,ho,hx,hQ,h0,hb,_⟩ := squared_distance_support_pole D hc hd x
  obtain ⟨B,hB,eB⟩ := Poincare.Manifold.exists_contMDiff_eq_near ho hQ hx
  let v := D.gradient F x
  rw [← K.planeTrace_local eG]
  suffices he : ∀ᶠ a in 𝓝[>] (0 : ℝ), K.planeTrace G x v + -a * K.planeTrace B x v ≤ 0 by
    have ht : ContinuousAt (fun a : ℝ => K.planeTrace G x v + -a * K.planeTrace B x v) 0 :=
      by fun_prop
    simpa only [neg_zero, zero_mul, add_zero] using le_of_tendsto ht.continuousWithinAt he
  filter_upwards [self_mem_nhdsWithin] with a ha
  change (0 : ℝ) < a at ha
  have hA : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => -a * B y) := contMDiff_const.mul hB
  have hstrict : ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → y ≠ x →
      G y + -a * B y < G x + -a * B x := by
    filter_upwards [hm,ho.mem_nhds hx,eG,eB] with y hy hy' he he'
    intro ht hn
    rw [he,he',eG.self_of_nhds,eB.self_of_nhds,h0,mul_zero,add_zero]
    exact (add_lt_of_neg_right _
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ha)
        ((sq_pos_of_pos (dist_pos.mpr hn.symm)).trans_le (hb y hy')))).trans_le (hy ht)
  have hu := h.strict_max hc hd hsec (φ := fun y => G y + -a * B y) (hG.add hA) hstrict
  change K.planeTrace (fun y => G y + -a * B y) x v ≤ 0 at hu
  simp only [planeTrace, D.hessian_add hG hA, D.hessian_const_mul] at hu ⊢
  linarith only [hu]

end KahlerRigidity.Liu.ParallelComplexStructure
