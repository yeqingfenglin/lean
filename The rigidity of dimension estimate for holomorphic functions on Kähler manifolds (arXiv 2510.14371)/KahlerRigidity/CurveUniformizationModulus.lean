import KahlerRigidity.CurveUniformizationLimit
import Mathlib.Topology.Homotopy.Lifting

/-!
# Gluing local holomorphic functions of prescribed modulus

Ratios of local realizations have constant modulus one, and hence are
locally constant. Give the phase group the discrete topology and lift
the identity through its covering bundle.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Filter Set Metric InnerProductSpace
open scoped Manifold Topology

namespace KahlerRigidity.Liu.Curve

local notation "E₁" => (Fin 1 → ℂ)
local notation "I₁" => 𝓘(ℂ,E₁)
local notation "Iℂ" => 𝓘(ℂ,ℂ)

variable {X : Type*} [MetricSpace X] [ChartedSpace E₁ X] {x : X}
    {p : X} {f : X → ℂ} {R : ℝ}

open scoped Bundle

/-- Phases with the discrete topology. -/
@[ext] structure Phase where
  val : ℂ
  norm : ‖val‖ = 1

instance : TopologicalSpace Phase := ⊥

instance : DiscreteTopology Phase := ⟨rfl⟩

private def rotate (g : X → X → ℂ) (i j x : X) (v : Phase) : Phase :=
  if h : ‖v.val * g i x / g j x‖ = 1 then ⟨_,h⟩ else v

omit [MetricSpace X] [ChartedSpace E₁ X] in
private theorem rotate_self (g : X → X → ℂ) (i x : X) (v : Phase) :
    rotate g i i x v = v := by
  unfold rotate
  split_ifs with h
  · have hx : g i x ≠ 0 := by
      intro hx
      simp [hx] at h
    exact Phase.ext (mul_div_cancel_right₀ _ hx)
  · rfl

variable {a : X → ℝ} {g : X → X → ℂ} {U : X → Set X}

omit [MetricSpace X] [ChartedSpace E₁ X] in
private theorem rotate_val (he : ∀ i, ∀ z ∈ U i, ‖g i z‖ = a z)
    {i j x : X} (hi : x ∈ U i) (hj : x ∈ U j) (hx : a x ≠ 0) (v : Phase) :
    (rotate g i j x v).val = v.val * g i x / g j x := by
  have h : ‖v.val * g i x / g j x‖ = 1 := by
    rw [norm_div,norm_mul,v.norm,he i x hi,he j x hj,one_mul,div_self hx]
  simp only [rotate,dif_pos h]

omit [MetricSpace X] [ChartedSpace E₁ X] in
private theorem rotate_mul (he : ∀ i, ∀ z ∈ U i, ‖g i z‖ = a z)
    (hzero : ∀ i, ∀ z ∈ U i, a z = 0 → i = z)
    {i j x : X} (hi : x ∈ U i) (hj : x ∈ U j) (v : Phase) :
    (rotate g i j x v).val * g j x = v.val * g i x := by
  by_cases hx : a x = 0
  · rw [hzero i _ hi hx,hzero j _ hj hx,rotate_self g x x v]
  rw [rotate_val he hi hj hx,div_mul_cancel₀]
  exact fun h => hx ((he j x hj).symm.trans (by rw [h,norm_zero]))

variable [IsManifold I₁ 1 X]

private theorem locally_constant_phase (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt I₁ Iℂ f y)
    (hn : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) : ∀ᶠ y in 𝓝 x, f y = f x := by
  let c := centered x
  have hd : ∀ᶠ z in 𝓝 (c.e x), DifferentiableAt ℂ (f ∘ c.e.symm) z := by
    filter_upwards [c.e.open_target.mem_nhds (c.e.map_source c.src),
      (c.e.tendsto_symm c.src).eventually hf] with z hz hd
    exact (hd.comp z (c.inv z hz)).differentiableAt
  have hmax : IsLocalMax (Norm.norm ∘ f ∘ c.e.symm) (c.e x) := by
    filter_upwards [(c.e.tendsto_symm c.src).eventually hn] with z hz
    simp only [Function.comp_apply,c.e.left_inv c.src,hz,hn.self_of_nhds,le_rfl]
  have he := Complex.eventually_eq_of_isLocalMax_norm hd hmax
  filter_upwards [c.e.open_source.mem_nhds c.src,(c.e.continuousAt c.src).eventually he]
    with y hy heq
  simpa [c.e.left_inv hy,c.e.left_inv c.src] using heq

private def phaseBundle (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x)
    (he : ∀ i, ∀ z ∈ U i, ‖g i z‖ = a z)
    (hzero : ∀ i, ∀ z ∈ U i, a z = 0 → i = z)
    (hg : ∀ i, ∀ z ∈ U i, MDifferentiableAt I₁ Iℂ (g i) z) :
    FiberBundleCore X X Phase where
  baseSet := U
  isOpen_baseSet := hU
  indexAt := id
  mem_baseSet_at := hx
  coordChange := rotate g
  coordChange_self := fun i x _ v => rotate_self _ _ _ _
  continuousOn_coordChange := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [rotate_self g i] using
        (continuous_snd.continuousOn (s:=((U i ∩ U i) ×ˢ (univ : Set Phase))))
    intro q hq
    have hn (y : X) (hy : y ∈ U i ∩ U j) : a y ≠ 0 :=
      fun h => hij ((hzero i _ hy.1 h).trans (hzero j _ hy.2 h).symm)
    have hm := ((hU i).inter (hU j)).eventually_mem hq.1
    let F := (fun _ => q.2.val) * g i / g j
    have hf : ∀ᶠ y in 𝓝 q.1, MDifferentiableAt I₁ Iℂ F y := by
      filter_upwards [hm] with y hy
      exact (mdifferentiableAt_const.mul (hg i _ hy.1)).div (hg j _ hy.2)
        (norm_ne_zero_iff.mp ((he j _ hy.2).trans_ne (hn y hy)))
    have hh : ∀ᶠ y in 𝓝 q.1, ‖F y‖ = 1 := by
      filter_upwards [hm] with y hy
      change ‖q.2.val * g i y / g j y‖ = 1
      rw [← rotate_val he hy.1 hy.2 (hn y hy),Phase.norm]
    have hv := locally_constant_phase hf hh
    have hv' : ∀ᶠ t : X × Phase in 𝓝 q, t.2 = q.2 := continuousAt_snd.eventually
      ((isOpen_discrete ({q.2} : Set Phase)).mem_nhds (mem_singleton _))
    refine ContinuousAt.continuousWithinAt
      (continuousAt_const (y:=rotate g i j q.1 q.2) |>.congr ?_)
    filter_upwards [hv', continuousAt_fst.eventually (hm.and hv)] with t ht ht'
    apply Phase.ext
    rw [ht,rotate_val he hq.1.1 hq.1.2 (hn q.1 hq.1),
      rotate_val he ht'.1.1 ht'.1.2 (hn t.1 ht'.1)]
    exact ht'.2.symm
  coordChange_comp := by
    intro i j k z hz v
    by_cases h : a z = 0
    · rw [hzero i _ hz.1.1 h,hzero j _ hz.1.2 h,hzero k _ hz.2 h,rotate_self g z z v,rotate_self g z z v]
    have hgj : g j z ≠ 0 := norm_ne_zero_iff.mp ((he j _ hz.1.2).trans_ne h)
    apply Phase.ext
    rw [rotate_val he hz.1.2 hz.2 h,rotate_val he hz.1.1 hz.1.2 h,
      rotate_val he hz.1.1 hz.2 h,div_mul_cancel₀ _ hgj]

theorem glue_modulus [SimplyConnectedSpace X]
    (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x)
    (he : ∀ i, ∀ z ∈ U i, ‖g i z‖ = a z)
    (hzero : ∀ i, ∀ z ∈ U i, a z = 0 → i = z)
    (hg : ∀ i, ∀ z ∈ U i, MDifferentiableAt I₁ Iℂ (g i) z) :
    ∃ G : X → ℂ, MDifferentiable I₁ Iℂ G ∧ ∀ x, ‖G x‖ = a x := by
  let _ : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E₁ X
  let B := phaseBundle hU hx he hzero hg
  have hcov : IsCoveringMap B.proj := FiberBundle.isCoveringMap (F:=Phase) (E:=B.Fiber)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let v₀ : Phase := ⟨1,norm_one⟩
  obtain ⟨s,⟨_,hs⟩,_⟩ := hcov.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ ⟨x₀,v₀⟩ rfl
  have hproj (z : X) : (s z).proj = z := congrFun hs z
  let G (z : X) := (s z).snd.val * g z z
  refine ⟨G,?_,fun z => ?_⟩
  · intro x
    let v (z : X) := (B.localTriv x (s z)).2
    have hm : s x ∈ (B.localTriv x).source := by
      change (s x).proj ∈ U x
      rw [hproj]
      exact hx x
    have hv : ContinuousAt v x :=
      ((B.localTriv x).continuousOn.continuousAt
        ((B.localTriv x).open_source.mem_nhds hm) |>.comp s.continuous.continuousAt).snd
    have hc : ∀ᶠ z in 𝓝 x, v z = v x := hv.eventually
      ((isOpen_discrete ({v x} : Set Phase)).mem_nhds (mem_singleton _))
    refine (mdifferentiableAt_const (c:=(v x).val) |>.mul (hg x x (hx x))).congr_of_eventuallyEq ?_
    filter_upwards [hc,(hU x).mem_nhds (hx x)] with z hz hzx
    change G z = (v x).val * g x z
    rw [← hz]
    have hl (p : B.TotalSpace) (hp : p.proj ∈ U x) :
        (B.localTriv x p).2.val * g x p.proj = p.snd.val * g p.proj p.proj :=
      rotate_mul he hzero (hx p.proj) hp p.snd
    have he := hl (s z) (by rw [hproj]; exact hzx)
    simpa only [G,v,hproj] using he.symm
  · unfold G
    rw [norm_mul,Phase.norm,he z z (hx z),one_mul]

namespace LogPole

open Classical in
def modulus (P : LogPole f p) (w : X → ℝ) (y : X) : ℝ :=
  if y = p then 0 else Real.exp (w y + P.l y)

variable (P : LogPole f p) {w : X → ℝ}

omit [IsManifold I₁ 1 X] in
theorem modulus_zero (w : X → ℝ) {y : X} : P.modulus w y = 0 ↔ y = p := by
  simp [modulus,Real.exp_ne_zero]

omit [IsManifold I₁ 1 X] in
theorem local_modulus (hw : ∀ x, HarmonicGerm (w + P.weight x) x) (x : X) :
    ∃ G : X → ℂ, ∀ᶠ y in 𝓝 x, ‖G y‖ = P.modulus w y ∧
      (P.modulus w y = 0 → x = y) ∧ MDifferentiableAt I₁ Iℂ G y := by
  obtain ⟨F,hF,h⟩ := hw x
  have he : ∀ᶠ y in 𝓝 x, MDifferentiableAt I₁ Iℂ (Complex.exp ∘ F) y :=
    hF.mono fun y hy => (Complex.differentiable_exp _).comp_mdifferentiableAt hy
  by_cases hx : x = p
  · subst x
    rw [P.weight_p,add_zero] at h
    let c := ((P.s:ℂ)⁻¹)
    refine ⟨((fun _ => c) * f) * (Complex.exp ∘ F),?_⟩
    filter_upwards [P.local_eq,h,he] with y hy hh ht
    refine ⟨?_,fun h => (P.modulus_zero w |>.mp h).symm,
      (mdifferentiableAt_const.mul (P.hol y)).mul ht⟩
    by_cases hne : y = p
    · simp [hne,P.zero,modulus]
    have hn := (hy.2 hne).1
    simp only [modulus,if_neg hne,(hy.2 hne).2,Pi.mul_apply,norm_mul,
      Function.comp_apply,Complex.norm_exp,c,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos P.pos,Real.exp_add,Real.exp_sub,
      Real.exp_log (norm_pos_iff.mpr hn),Real.exp_log P.pos,hh]
    ring
  rw [P.weight_of_ne hx] at h
  refine ⟨Complex.exp ∘ F,?_⟩
  filter_upwards [h,he,isOpen_compl_singleton.mem_nhds (show x ∈ ({p} : Set X)ᶜ from hx)]
    with y hh ht hy
  exact ⟨by simp [modulus,show y ≠ p from hy,Complex.norm_exp,← hh],
    fun h => (hy ((P.modulus_zero w).mp h)).elim,ht⟩

theorem realize [SimplyConnectedSpace X] (hw : ∀ x, HarmonicGerm (w + P.weight x) x) :
    ∃ G : X → ℂ, MDifferentiable I₁ Iℂ G ∧ ∀ x, ‖G x‖ = P.modulus w x := by
  choose g hg using P.local_modulus hw
  choose U hU ho hx using fun x => _root_.mem_nhds_iff.mp (hg x)
  exact glue_modulus (g:=g) ho hx (fun i y hy => (hU i hy).1)
    (fun i y hy => (hU i hy).2.1) (fun i y hy => (hU i hy).2.2)

theorem singleton_function [SimplyConnectedSpace X] [NoncompactSpace X] (P : LogPole f p) :
    ∃ G : X → ℂ, MDifferentiable I₁ Iℂ G ∧ (∀ x, G x = 0 ↔ x = p) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ x, ‖G x‖ ≤ M * max ‖f x‖ P.s := by
  obtain ⟨w,hw,C,hC⟩ := P.potential
  obtain ⟨G,hG,h⟩ := P.realize hw
  refine ⟨G,hG,fun x => ?_,Real.exp C,Real.exp_pos C,fun x => ?_⟩
  · rw [← norm_eq_zero,h,P.modulus_zero]
  rw [h,modulus]
  have ht := P.pos.trans_le (le_max_right ‖f x‖ P.s)
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le ht.le
  rw [← Real.exp_log ht,← Real.exp_add,Real.exp_le_exp]
  linarith [hC x,P.nonpos x]

end LogPole

end KahlerRigidity.Liu.Curve
