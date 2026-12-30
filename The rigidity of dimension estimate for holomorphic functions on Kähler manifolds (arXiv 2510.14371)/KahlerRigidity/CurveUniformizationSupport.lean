import KahlerRigidity.FlatCurve
import KahlerRigidity.LiuThreeCircle
import KahlerRigidity.LiuLocalMetric

/-!
# A logarithmic comparison with several poles on complex curves

In real dimension two a negative complex Hessian trace in one nonzero
direction has the same sign in every nonzero direction. Hence Calabi's
shifted support functions can be added even though their minimizing
geodesics need not agree. This yields a simultaneous test at the cut loci
of finitely many distinct points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set PoincareMT
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {g : RiemannianMetric 2 X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {ι : Type*}

local notation "T" => TangentSpace (𝓡 2)

omit [ConnectedSpace X] in
private theorem trace_negative_everywhere {x : X} {F : X → ℝ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F)
    {u : T x} (hu : D.hessian F x u u + D.hessian F x (K.J x u) (K.J x u) < 0)
    (v : T x) (hv : v ≠ 0) :
    D.hessian F x v v + D.hessian F x (K.J x v) (K.J x v) < 0 := by
  obtain ⟨a,b,h⟩ := K.curve_tangent_coordinates x v hv u
  rw [h] at hu
  have he : D.hessian F x (a • K.J x v + b • v) (a • K.J x v + b • v) +
      D.hessian F x (K.J x (a • K.J x v + b • v)) (K.J x (a • K.J x v + b • v)) =
      (a^2+b^2) * (D.hessian F x v v + D.hessian F x (K.J x v) (K.J x v)) := by
    simp only [D.hessian_eq_inner_connection_gradient (hF x), map_add, map_smul, add_apply,
      smul_apply, K.sq, map_neg, smul_eq_mul, neg_apply]
    ring
  rw [he] at hu
  exact lt_of_not_ge fun hn => hu.not_ge (mul_nonneg (by positivity) hn)

omit [ConnectedSpace X] in
private theorem smooth_log_extension {ρ : X → ℝ} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hρ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ U) (hp : 0 < ρ x) :
    ∃ F : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] Real.log ∘ ρ := by
  let V := U ∩ ρ ⁻¹' Ioi 0
  have hV : IsOpen V := hρ.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  refine Poincare.Manifold.exists_contMDiff_eq_near hV ?_ (show x ∈ V from ⟨hx,hp⟩)
  intro y hy
  exact ((Real.contDiffAt_log.mpr (show 0 < ρ y from hy.2).ne').comp_contMDiffAt
    (hρ.contMDiffAt (hU.mem_nhds hy.1))).contMDiffWithinAt

/-- On a curve every nonzero tangent direction measures the sign of the
same complex trace. Hence a single direction works for all the poles. -/
theorem curve_log_support (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    (p x : X) {ε : ℝ} (he : 0 < ε) (hl : ε < dist p x) :
    ∃ G : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ G ∧ G x = Real.log (dist p x - ε) ∧
      (∀ᶠ y in 𝓝 x, Real.log (dist p y - ε) ≤ G y) ∧
      ∀ v : T x, v ≠ 0 → D.hessian G x v v + D.hessian G x (K.J x v) (K.J x v) < 0 := by
  obtain ⟨U,ρ,V,hU,hx,hρ,heq,hmajor,hneg⟩ := log_distance_support K
    (K.radialParallelNonneg_iff.mpr (fun y w _ => K.sectional_nonneg hb y w)) hc p x
    (dist_pos.mp (he.trans hl)) he (hl.trans_eq (hd p x))
  rw [← hd] at heq
  obtain ⟨G,hG,hg⟩ := smooth_log_extension hU hx hρ
    (heq.symm ▸ sub_pos.mpr hl)
  refine ⟨G,hG,by rw [hg.self_of_nhds, Function.comp_apply, heq],?_,?_⟩
  · have ht : ContinuousAt (fun y => dist p y) x := continuousAt_const.dist continuousAt_id
    filter_upwards [hg, hU.mem_nhds hx, ht.eventually (lt_mem_nhds hl)] with y hy hyU hlt
    rw [hy]
    exact Real.log_le_log (sub_pos.mpr hlt) (by rw [hd]; exact hmajor y hyU)
  · rw [← D.hessian_eq_of_eventuallyEq hg, ← D.hessian_eq_of_eventuallyEq hg] at hneg
    exact K.trace_negative_everywhere hG hneg

omit [ConnectedSpace X] in
private theorem hessian_sum (D : LeviCivitaData g) {G : ι → X → ℝ}
    (hG : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (G i)) (s : Finset ι) (x : X) (v : T x) :
    D.hessian (fun y => ∑ i ∈ s, G i y) x v v = ∑ i ∈ s, D.hessian (G i) x v v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using D.hessian_const_mul 0 (fun _ => 1) x v v
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, D.hessian_add (hG i)
      (ContMDiff.sum (t := s) (f := G) (fun j _ => hG j)), ih]

/-- A positive interior maximum is incompatible with any nonempty finite
sum of logarithmic distance supports of positive weight. -/
theorem no_multipole_max [Fintype ι] [Nonempty ι] (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hb : K.NonnegativeBisectional)
    {f : X → ℂ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f)
    (hlin : ∀ y w, mvfderiv (𝓡 2) f y (K.J y w) = Complex.I * mvfderiv (𝓡 2) f y w)
    (p : ι → X) (x : X) {ε b : ℝ} (he : 0 < ε) (hl : ∀ i, ε < dist (p i) x)
    (hw : 0 < b) (hn : f x ≠ 0) :
    ¬ IsLocalMax (fun y => Real.log (‖f y‖^2) +
      (-2*b) * ∑ i, Real.log (dist (p i) y - ε)) x := by
  intro hm
  choose G hG hval hmaj hneg using fun i => K.curve_log_support hc hd hb (p i) x he (hl i)
  let u := fun y => (f y).re
  let v := fun y => (f y).im
  let W := fun y => u y * u y + v y * v y
  have hW (y : X) : W y = ‖f y‖^2 := Complex.normSq_eq_norm_sq _
  have hp : 0 < W x := by rw [hW]; exact pow_pos (norm_pos_iff.mpr hn) _
  obtain ⟨hu,hv⟩ := smooth_parts hf
  have hs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ W := (hu.mul hu).add (hv.mul hv)
  obtain ⟨F,hF,heq⟩ := smooth_log_extension isOpen_univ (mem_univ x) hs.contMDiffOn hp
  have hsum : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i, G i y) :=
    ContMDiff.sum (fun i _ => hG i)
  have hsum' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => (-2*b) * ∑ i, G i y) :=
    contMDiff_const.mul hsum
  have hm' : IsLocalMax (fun y => F y + (-2*b) * ∑ i, G i y) x := by
    have hev : ∀ᶠ y in 𝓝 x, ∀ i, Real.log (dist (p i) y - ε) ≤ G i y :=
      eventually_all.mpr hmaj
    filter_upwards [heq,hm,hev] with y hy hle hgy
    simp only [hy, heq.self_of_nhds, Function.comp_apply, hW, hval]
    exact (add_le_add le_rfl (mul_le_mul_of_nonpos_left
      (Finset.sum_le_sum (fun i _ => hgy i)) (by linarith : -2*b ≤ 0))).trans hle
  have htest (z : T x) :
      D.hessian (Real.log ∘ W) x z z +
        (-2*b) * ∑ i, D.hessian (G i) x z z ≤ 0 := by
    have h := D.hessian_nonpos_of_isLocalMax
      (f := fun y => F y + (-2*b) * ∑ i, G i y) (hF.add hsum') hm' z
    rw [D.hessian_add hF hsum', D.hessian_const_mul, D.hessian_eq_of_eventuallyEq heq,
      hessian_sum D hG] at h
    exact h
  obtain ⟨z,hz⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have h0 : D.hessian (Real.log ∘ W) x z z +
      D.hessian (Real.log ∘ W) x (K.J x z) (K.J x z) = 0 :=
    K.log_pair hu hv (K.isCR_of_mvfderiv hf hlin) hp z
  have ht : ∑ i, (D.hessian (G i) x z z +
      D.hessian (G i) x (K.J x z) (K.J x z)) < 0 :=
    Finset.sum_neg (fun i _ => hneg i z hz) Finset.univ_nonempty
  rw [Finset.sum_add_distrib] at ht
  linarith only [h0, htest z, htest (K.J x z), mul_neg_of_pos_of_neg hw ht]

end KahlerRigidity.Liu.ParallelComplexStructure
