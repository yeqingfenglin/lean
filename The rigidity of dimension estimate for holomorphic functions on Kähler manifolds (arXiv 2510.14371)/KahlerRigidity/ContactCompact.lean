import KahlerRigidity.ContactTest
import KahlerRigidity.ContactUnitVectors
import KahlerRigidity.ContactCutoff
import PoincareLib.Geometry.Riemannian.Normalization.Curvature.Bound

/-!
# A compact set of weighted radial curvature values

The logarithmic gradient may be singular at the pole. The unit length
identity on the contact set, together with a purely local curvature bound,
makes the cutoff evaluation tend to zero there.
-/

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

/-- A closed equality set, including its possible pole. -/
structure ContactSet (p : X) (F : X → ℝ) (S : Set X) : Prop where
  closed : IsClosed S
  test : ∀ x ∈ S, p ≠ x → K.LogContact p F x
  full : ∀ x ∈ S, p ≠ x → ∀ᶠ y in 𝓝 x, F y = Real.log (dist p y) → y ∈ S

def radialValue (p : X) (F : X → ℝ) (x : X) (v : TX x) : ℝ :=
  dist p x ^ 2 * K.radialPair (D.gradient F) x v v

def cutValue (p : X) (F : X → ℝ) (R : ℝ) (x : X) (v : TX x) : ℝ :=
  curvatureCutoff R (dist p x) * K.radialValue p F x v

def cutValues (p : X) (F : X → ℝ) (S : Set X) (R : ℝ) : Set ℝ :=
  {r | ∃ x ∈ S ∩ Metric.closedBall p R, ∃ v : TX x,
    g.inner x v v = 1 ∧ K.cutValue p F R x v = r}

variable {K} {p : X} {F : X → ℝ} {S : Set X}

theorem ContactSet.bound_near_pole (h : K.ContactSet p F S) (hc : MetricComplete g)
    (hd : ∀ a b, dist a b = (g.edist a b).toReal) (hb : K.NonnegativeBisectional) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ S → ∀ w : TX x, g.inner x w w = 1 →
      |K.radialValue p F x w| ≤ B := by
  obtain ⟨B,hB,hU⟩ := normalization_riemannEvaluation_locally_bounded D p
  refine ⟨B,?_⟩
  filter_upwards [hU] with x hx
  intro hs w hw
  by_cases hpx : p = x
  · subst x
    simpa only [radialValue, dist_self, zero_pow (by decide : 2 ≠ 0),
      zero_mul,abs_zero] using hB.le
  let u := D.gradient F x
  have hsec := K.radialParallelNonneg_iff.mpr (fun y v _ => K.sectional_nonneg hb y v)
  have hu : g.inner x u u = (dist p x ^ 2)⁻¹ := (h.test x hs hpx).norm hc hd hsec
  have he := hx ![u,K.J x u,w,K.J x w]
  change |D.curvatureTensor x u (K.J x u) w (K.J x w)| ≤ _ at he
  rw [Fin.prod_univ_four] at he
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show ![u,K.J x u,w,K.J x w] (2 : Fin 4) = w by rfl,
    show ![u,K.J x u,w,K.J x w] (3 : Fin 4) = K.J x w by rfl,
    RiemannianMetric.tangentNorm, K.isometry, hw, hu, Real.sqrt_one, mul_one] at he
  change |dist p x ^ 2 * D.curvatureTensor x u (K.J x u) w (K.J x w)| ≤ B
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  have hr := dist_pos.mpr hpx
  rw [Real.mul_self_sqrt (by positivity)]
  field_simp

theorem ContactSet.cut_tendsto_pole (h : K.ContactSet p F S) (hc : MetricComplete g)
    (hd : ∀ a b, dist a b = (g.edist a b).toReal) (hb : K.NonnegativeBisectional)
    (R : ℝ) {y : ℕ → X} (hy : Tendsto y atTop (𝓝 p)) (hs : ∀ i, y i ∈ S)
    (v : (i : ℕ) → TX (y i)) (hv : ∀ i, g.inner (y i) (v i) (v i) = 1) :
    Tendsto (fun i => K.cutValue p F R (y i) (v i)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := h.bound_near_pole hc hd hb
  have hr : Tendsto (fun i => dist p (y i)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := p)).dist hy
  have ht := (cutoff_tendsto_zero R hr (fun _ => dist_nonneg)).abs.mul
    (tendsto_const_nhds (x := B))
  rw [abs_zero, zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hy.eventually hB] with i hi
  rw [Real.norm_eq_abs, cutValue, abs_mul]
  exact mul_le_mul_of_nonneg_left (hi (hs i) (v i) (hv i)) (abs_nonneg _)

theorem ContactSet.compact_values (h : K.ContactSet p F S)
    (hc : MetricComplete g) (hd : ∀ a b, dist a b = (g.edist a b).toReal)
    (hb : K.NonnegativeBisectional) (R : ℝ) : IsCompact (K.cutValues p F S R) := by
  let : ProperSpace X := proper_of_complete hc hd
  have hs := (isCompact_closedBall p R).inter_left h.closed
  apply IsSeqCompact.isCompact
  intro r hr
  unfold cutValues at hr
  simp only [Set.mem_ofPred_eq] at hr
  choose y hy w hw he using hr
  obtain ⟨x,hx,φ,hφ,hx₀⟩ := hs.tendsto_subseq hy
  obtain ⟨v,ψ,hv,hψ,hlim⟩ := unit_vector_subseq g hx₀ (fun i => w (φ i)) (fun i => hw (φ i))
  refine ⟨K.cutValue p F R x v, ⟨x,hx,v,hv,rfl⟩,φ ∘ ψ,hφ.comp hψ,?_⟩
  have hxy : Tendsto (y ∘ (φ ∘ ψ)) atTop (𝓝 x) := hx₀.comp hψ.tendsto_atTop
  have heq : r ∘ (φ ∘ ψ) = fun i => K.cutValue p F R (y (φ (ψ i))) (w (φ (ψ i))) :=
    funext fun i => (he (φ (ψ i))).symm
  rw [heq]
  by_cases hpx : p = x
  · subst x
    rw [show K.cutValue p F R p v = 0 by simp [cutValue, radialValue]]
    exact h.cut_tendsto_pole hc hd hb R hxy (fun i => (hy _).1)
      (fun i => w (φ (ψ i))) (fun i => hw _)
  have hd₀ := (tendsto_const_nhds (x := p)).dist hxy
  have ht := (cutoff_cont_at (dist_pos.mpr hpx)
    (show dist p x ≤ R by rw [dist_comm]; exact hx.2)).tendsto.comp hd₀
  exact ht.mul ((hd₀.pow 2).mul
    (hlim _ (K.radialPair_reg (gradient_reg D (h.test x hx.1 hpx).reg))))

end KahlerRigidity.Liu.ParallelComplexStructure
