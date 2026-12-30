import KahlerRigidity.ContactCompact

/-! # Vanishing of every radial bisectional curvature on the contact set -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure

variable {n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
  {g : RiemannianMetric n X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 n) y
local notation "IT" => ((𝓡 n).prod (𝓡 n))
local notation "TX" => TangentSpace (𝓡 n)

omit [ConnectedSpace X] in
theorem radial_bound_all {x : X} {u : TX x} {q b : ℝ}
    (h : ∀ w, g.inner x w w = 1 →
      q * D.curvatureTensor x u (K.J x u) w (K.J x w) ≤ b) :
    ∀ v, q * D.curvatureTensor x u (K.J x u) v (K.J x v) ≤ b * g.inner x v v := by
  intro v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, curvature_zero_third, mul_zero, le_refl]
  have hvv := g.pos x v hv
  let c := (Real.sqrt (g.inner x v v))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have he : c ^ 2 * g.inner x v v = 1 := by
    unfold c
    rw [inv_pow, Real.sq_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  have hh := h (c • v) (by
    simp only [map_smul,smul_apply,smul_eq_mul]
    linarith only [he])
  rw [map_smul, D.curvatureTensor_smul_third, D.curvatureTensor_smul_last] at hh
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hc)).mp
  linarith only [hh, congrArg (fun t => b * t) he]

variable {K} {p : X} {F : X → ℝ} {S : Set X} {x : X}

omit [ConnectedSpace X] in
theorem radialValue_eq (p : X) (F : X → ℝ) (x : X) (w : TX x) :
    K.radialValue p F x w = dist p x ^ 2 * D.curvatureTensor x (D.gradient F x)
      (K.J x (D.gradient F x)) w (K.J x w) := rfl

omit [ConnectedSpace X] in
private theorem bound_of_max {M R : ℝ}
    (hM : ∀ a ∈ K.cutValues p F S R, a ≤ M) (hs : x ∈ S) (hr : 0 < dist p x)
    (hlt : dist p x < R) (v : TX x) (hv : g.inner x v v = 1) :
    K.radialValue p F x v ≤ curvatureBarrier R M (Real.log (dist p x)) := by
  apply (mul_le_mul_iff_of_pos_left (cutoff_pos hr hlt)).mp
  rw [cutoff_mul_barrier hr hlt]
  exact hM _ ⟨x,⟨hs,Metric.mem_closedBall.mpr ((dist_comm x p).trans_le hlt.le)⟩,v,hv,rfl⟩

theorem ContactSet.weighted_max (h : K.ContactSet p F S)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : M ∈ K.cutValues p F S R) (hmax : ∀ a ∈ K.cutValues p F S R, a ≤ M) :
    M ≤ 12 / R ^ 2 := by
  by_contra! hgt
  have hpos : 0 < M := lt_trans (by positivity) hgt
  obtain ⟨y,⟨hy,hR'⟩,w,hw,hval⟩ := hM
  have hpy : p ≠ y := by
    intro he
    subst y
    simp [cutValue, radialValue] at hval
    exact hpos.ne hval
  have hr := dist_pos.mpr hpy
  have hlt : dist p y < R := by
    apply lt_of_le_of_ne ((dist_comm p y).trans_le (Metric.mem_closedBall.mp hR'))
    intro he
    rw [cutValue, he, cutoff_outer hR, zero_mul] at hval
    exact hpos.ne hval
  have ht := h.test y hy hpy
  obtain ⟨b,hb',eb,hcontra⟩ := barrier_test hR (ht.touch.trans_lt (Real.log_lt_log hr hlt)) hgt
  apply hcontra.not_ge
  apply ht.curvature_test hc hd hb hb' hw
  · rw [eb.self_of_nhds, ht.radius, ht.touch]
    apply (mul_left_cancel₀ (cutoff_pos hr hlt).ne')
    rw [cutoff_mul_barrier hr hlt]
    rw [cutValue, radialValue_eq] at hval
    exact hval
  · have hy' : ContinuousAt F y := (Filter.Eventually.self_of_nhds ht.reg).continuousAt
    have hd' : ContinuousAt (fun z => dist p z) y := continuousAt_const.dist continuousAt_id
    filter_upwards [h.full y hy hpy, hy'.tendsto.eventually eb, hd'.eventually (lt_mem_nhds hr),
      hd'.eventually (gt_mem_nhds hlt)] with z hz he h₁ h₂
    intro hf
    rw [he,hf,weight_log h₁]
    apply K.radial_bound_all
    intro v hv
    rw [← radialValue_eq]
    exact bound_of_max (K := K) (F := F) (x := z) hmax (hz hf) h₁ h₂ v hv

/-- The cutoff proof needs equality at the individual point, without a
prior smooth parametrization of the contacts or a splitting theorem. -/
theorem ContactSet.vanish (h : K.ContactSet p F S)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) (hx : x ∈ S) (hpx : p ≠ x) (v : TX x) :
    D.curvatureTensor x (D.gradient F x) (K.J x (D.gradient F x)) v (K.J x v) = 0 := by
  have hr := dist_pos.mpr hpx
  have hu (w : TX x) (hw : g.inner x w w = 1) : K.radialValue p F x w ≤ 0 := by
    have hn : 0 ≤ K.radialValue p F x w := by
      rw [radialValue_eq]
      exact mul_nonneg (sq_nonneg _) (hb x (D.gradient F x) w)
    apply le_of_eq
    apply cutoff_vanish hr hn
    intro R hR
    have hm : K.cutValue p F R x w ∈ K.cutValues p F S R :=
      ⟨x, ⟨hx, Metric.mem_closedBall.mpr ((dist_comm x p).trans_le hR.le)⟩, w, hw, rfl⟩
    obtain ⟨M,hM,hmax⟩ := (h.compact_values hc hd hb R).exists_isMaxOn
      ⟨_,hm⟩ continuousOn_id
    exact (show K.cutValue p F R x w ≤ M from hmax hm).trans
      (h.weighted_max hc hd hb (hr.trans hR) hM (fun _ h₀ => hmax h₀))
  have hz := K.radial_bound_all (x := x) (u := D.gradient F x)
    (q := dist p x ^ 2) (b := 0) (fun w hw => (radialValue_eq (K := K) p F x w).symm.trans_le (hu w hw)) v
  rw [zero_mul] at hz
  exact le_antisymm (nonpos_of_mul_nonpos_right hz (sq_pos_of_pos hr)) (hb x _ _)

end KahlerRigidity.Liu.ParallelComplexStructure
