import CheegerColding.FamilyTransverse

/-!
# Localizing an affine perturbation by a smooth bump
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace CheegerColding.Parity

open Module
open scoped ContDiff Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ,E) ∞ X]
  {a : X} {G : X → V}

def perturb (G : X → V) (β : SmoothBumpFunction 𝓘(ℝ,E) a)
    (q : AffineParams E V) (x : X) :=
  G x + q.1 (β x • chartAt E a x) + β x • q.2

omit [T2Space X] [IsManifold 𝓘(ℝ,E) ∞ X] in
@[simp] theorem perturb_zero (β : SmoothBumpFunction 𝓘(ℝ,E) a) :
    perturb G β 0 = G := by ext; simp [perturb]

omit [T2Space X] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem perturb_eq (β : SmoothBumpFunction 𝓘(ℝ,E) a) (q : AffineParams E V)
    {B : Set X} (h : tsupport β ⊆ Bᶜ) : EqOn (perturb G β q) G B := by
  intro x hx
  have hβ : β x = 0 := by
    by_contra hn
    exact h (subset_closure (show x ∈ Function.support β from hn)) hx
  simp [perturb,hβ]

theorem perturb_smooth (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G)
    (β : SmoothBumpFunction 𝓘(ℝ,E) a) (q : AffineParams E V) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ (perturb G β q) :=
  (hG.add (q.1.contMDiff.comp (β.contMDiff_smul contMDiffOn_chart))).add
    (β.contMDiff.smul contMDiff_const)

theorem perturb_continuous (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G)
    (β : SmoothBumpFunction 𝓘(ℝ,E) a) : Continuous (Function.uncurry (perturb G β)) := by
  have hc := (β.contMDiff_smul contMDiffOn_chart).continuous
  exact ((hG.continuous.comp continuous_snd).add
    (continuous_fst.fst.clm_apply (hc.comp continuous_snd))).add
    ((β.continuous.comp continuous_snd).smul continuous_fst.snd)

theorem perturb_joint (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G)
    (β : SmoothBumpFunction 𝓘(ℝ,E) a) {b : X} {u : E}
    (hu : u ∈ (chartAt E b).target) (q : AffineParams E V) :
    ContDiffAt ℝ ∞ (fun z : AffineParams E V × E =>
      perturb G β z.1 ((chartAt E b).symm z.2)) (q,u) := by
  have hc := smooth_in_chart (β.contMDiff_smul contMDiffOn_chart) hu
  exact (((smooth_in_chart hG hu).comp (q,u) contDiffAt_snd).add
    ((contDiffAt_fst.comp _ contDiffAt_fst).clm_apply (hc.comp _ contDiffAt_snd))).add
      (((smooth_in_chart β.contMDiff hu).comp _ contDiffAt_snd).smul
        (contDiffAt_snd.comp _ contDiffAt_fst))

variable [FiniteDimensional ℝ V]

theorem perturb_stable (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G)
    (β : SmoothBumpFunction 𝓘(ℝ,E) a) {S : Set X} (hs : IsCompact S)
    (hr : ∀ x ∈ S, TransverseAt E G x) :
    ∀ᶠ q : AffineParams E V in 𝓝 0, ∀ x ∈ S, TransverseAt E (perturb G β q) x := by
  apply hs.eventually_forall_of_forall_eventually
  intro x hx
  apply TransverseAt.stable (by simpa using hr x hx) (perturb_continuous hG β).continuousAt
  exact fun b hb => perturb_joint hG β ((chartAt E b).map_source hb) _

omit [T2Space X] in
theorem perturb_dense (hG : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ G)
    (β : SmoothBumpFunction 𝓘(ℝ,E) a) :
    Dense {q : AffineParams E V | ∀ x, (β : X → ℝ) =ᶠ[𝓝 x] 1 →
      TransverseAt E (perturb G β q) x} := by
  let e := chartAt E a
  have hd : ∀ z ∈ e.target, ContDiffAt ℝ ∞ (G ∘ e.symm) z :=
    fun _ hz => smooth_in_chart hG hz
  apply (dense_regular_affine hd).mono
  intro q hq x hx
  refine or_iff_not_imp_left.mpr fun hz => ⟨a,?_,?_⟩
  · exact β.support_subset_source (show β x ≠ 0 by rw [hx.eq_of_nhds]; exact one_ne_zero)
  have hxs : x ∈ e.source :=
    β.support_subset_source (show β x ≠ 0 by rw [hx.eq_of_nhds]; exact one_ne_zero)
  have hu := e.map_source hxs
  have he : (perturb G β q ∘ e.symm) =ᶠ[𝓝 (e x)]
      (fun z => (G ∘ e.symm) z + q.1 z + q.2) := by
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hxs] using (e.symm.continuousAt hu).tendsto
    filter_upwards [ht.eventually hx,e.open_target.eventually_mem hu] with z hβ hz'
    simp only [Function.comp_apply,perturb,hβ,Pi.one_apply,one_smul]
    rw [show chartAt E a = e from rfl,e.right_inv hz']
  have hf := (((hd _ hu).differentiableAt (by decide)).hasFDerivAt.add
    q.1.hasFDerivAt).add_const q.2
  rw [he.fderiv_eq,show fderiv ℝ (fun z => (G ∘ e.symm) z + q.1 z + q.2) (e x) =
    fderiv ℝ (G ∘ e.symm) (e x) + q.1 from hf.fderiv]
  apply hq _ hu
  refine he.eq_of_nhds.symm.trans ?_
  rw [Function.comp_apply,e.left_inv hxs]
  exact not_ne_iff.mp hz

end CheegerColding.Parity