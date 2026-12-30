import KahlerRigidity.ExtremalSplitEvolution
import KahlerRigidity.ContactUnitVectors

/-!
# The compact spacetime unit-vector maximum

This is the time-dependent version of the local-frame argument in
`ContactUnitVectors`. The same subsequence works for all jointly
continuous bilinear forms, including the complex Hessian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure
open Bundle Manifold

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y

def PairJoint (Q : ℝ → (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ) (t : ℝ) (x : X) : Prop :=
  ∀ V W : TM, SmoothField V x → SmoothField W x →
    ContinuousAt (fun p : ℝ × X => Q p.1 p.2 (V p.2) (W p.2)) (t,x)

private theorem field_expansion_limit {x : X} {y : ℕ → X}
    (hy : Tendsto y atTop (𝓝 x)) {w : (i : ℕ) → TX (y i)} {v : TX x}
    {ι : Type*} [Fintype ι] (E : ι → ((z : X) → TX z)) (hE : ∀ j, SmoothField (E j) x)
    {c : ℕ → ι → ℝ} {d : ι → ℝ} (hc : ∀ j, Tendsto (fun i => c i j) atTop (𝓝 (d j)))
    (hw : ∀ᶠ i in atTop, w i = ∑ j, c i j • E j (y i)) (hv : v = ∑ j, d j • E j x)
    {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t))
    (Q : ℝ → (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ) (hQ : PairJoint Q t x) :
    Tendsto (fun i => Q (s i) (y i) (w i) (w i)) atTop (𝓝 (Q t x v v)) := by
  have he (r : ℝ) (z : X) (a : ι → ℝ) :
      Q r z (∑ j, a j • E j z) (∑ k, a k • E k z) =
        ∑ j, ∑ k, a j * (a k * Q r z (E j z) (E k z)) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hv, he]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => (hc j).mul ((hc k).mul
      ((hQ _ _ (hE j) (hE k)).tendsto.comp (hs.prodMk_nhds hy))))
  filter_upwards [hw] with i hi
  rw [hi, he]
  rfl

/-- A single extraction works for the metric as well as curvature. -/
theorem space_time_unit_subseq (g : RiemannianMetric m X)
    {x : X} {y : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t))
    (w : (i : ℕ) → TX (y i)) (hw : ∀ i, g.inner (y i) (w i) (w i) = 1) :
    ∃ (v : TX x) (φ : ℕ → ℕ), g.inner x v v = 1 ∧ StrictMono φ ∧
      ∀ Q : ℝ → (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ, PairJoint Q t x →
        Tendsto (fun i => Q (s (φ i)) (y (φ i)) (w (φ i)) (w (φ i))) atTop (𝓝 (Q t x v v)) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 m) : X → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : FiniteDimensional ℝ (TX x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) x
  let b := g.orthonormalBasis x
  let e := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) x
  let L (z : X) : TX z →L[ℝ] TX x := (e.symmL ℝ x) ∘L (e.continuousLinearMapAt ℝ z)
  let Linv (z : X) : TX x →L[ℝ] TX z := (e.symmL ℝ z) ∘L (e.continuousLinearMapAt ℝ x)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  have hL : ∀ᶠ z in 𝓝 x, ‖L z‖ < 2 :=
    eventually_norm_symmL_trivializationAt_self_comp_lt (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : X → Type _) x one_lt_two
  let u := fun i => L (y i) (w i)
  have hbd : ∀ᶠ i in atTop, u i ∈ Metric.closedBall (0 : TX x) 2 := by
    filter_upwards [hy.eventually hL] with i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    have hwi : ‖w i‖ = 1 := by
      change Real.sqrt (g.inner (y i) (w i) (w i)) = 1
      rw [hw, Real.sqrt_one]
    exact ((L (y i)).le_opNorm _).trans (by rw [hwi,mul_one]; exact hi.le)
  obtain ⟨v,_,φ,hφ,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq' hbd.frequently
  let ι := Fin (Module.finrank ℝ (TX x))
  let E : ι → ((z : X) → TX z) :=
    fun j => FiberBundle.extend (EuclideanSpace ℝ (Fin m)) (b j)
  have hE (j : ι) : SmoothField (E j) x := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with z hz
    exact (LeviCivitaData.contMDiffOn_extend_baseSet x (b j)).contMDiffAt
      (e.open_baseSet.mem_nhds hz)
  have hyt := hy.comp hφ.tendsto_atTop
  have he : ∀ᶠ i in atTop, w (φ i) =
      ∑ j, b.repr (u (φ i)) j • E j (y (φ i)) := by
    filter_upwards [hyt.eventually (e.open_baseSet.mem_nhds hx)] with i hi
    change y (φ i) ∈ e.baseSet at hi
    have hR (j : ι) : E j (y (φ i)) = Linv (y (φ i)) (b j) := by
      simp only [Linv, ContinuousLinearMap.comp_apply, E, FiberBundle.extend]
      rw [e.symmL_apply hi, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    simp_rw [hR, ← map_smul, ← map_sum, OrthonormalBasis.sum_repr]
    simp only [Linv, u, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hi]
  have hv : v = ∑ j, b.repr v j • E j x := by
    simp only [E, FiberBundle.extend_apply_self, OrthonormalBasis.sum_repr]
  have hc (j : ι) : Tendsto (fun i => b.repr (u (φ i)) j) atTop (𝓝 (b.repr v j)) := by
    simp only [OrthonormalBasis.repr_apply_apply]
    exact tendsto_const_nhds.inner ht
  have hlim (Q : ℝ → (z : X) → TX z →ₗ[ℝ] TX z →ₗ[ℝ] ℝ) (hQ : PairJoint Q t x) :=
    field_expansion_limit (w := fun i => w (φ i)) hyt E hE hc he hv (hs.comp hφ.tendsto_atTop) Q hQ
  refine ⟨v,φ,?_,hφ,hlim⟩
  apply tendsto_nhds_unique (hlim (fun _ => metricPair g)
    (fun V W hV hW => by
      have hd : ContinuousAt (Prod.snd : ℝ × X → X) (t,x) := continuousAt_snd
      exact (metricPair_reg g x V W hV hW).tendsto.comp hd.tendsto))
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hw (φ i)).symm)

def planePair (K : ParallelComplexStructure D) (f : ℝ × X → ℝ) (t : ℝ) (x : X) :
    TX x →ₗ[ℝ] TX x →ₗ[ℝ] ℝ :=
  let A := D.connection (D.gradient (fun y => f (t,y))) x
  LinearMap.mk₂ ℝ (fun v w => g.inner x (A v) w + g.inner x (A (K.J x v)) (K.J x w))
    (fun v w u => by simp only [map_add,add_apply]; ring)
    (fun t v w => by simp only [map_smul,smul_apply,smul_eq_mul]; ring)
    (fun v w u => by simp only [map_add]; ring)
    (fun t v w => by simp only [map_smul,smul_eq_mul]; ring)

variable {f : ℝ × X → ℝ} {t : ℝ}

theorem planePair_eq (K : ParallelComplexStructure D) (hf : LogHeat D f)
    (ht : 0 < t) (x : X) (v : TX x) :
    planePair K f t x v v = K.planeTrace (fun y => f (t,y)) x v := by
  unfold planeTrace
  rw [D.hessian_eq_inner_connection_gradient (hf.slice ht x),
    D.hessian_eq_inner_connection_gradient (hf.slice ht x)]
  rfl

theorem planePair_joint (K : ParallelComplexStructure D) (hf : LogHeat D f)
    (ht : 0 < t) (x : X) : PairJoint (planePair K f) t x := by
  have aux {V W : TM} (hV : SmoothField V x) (hW : SmoothField W x) :
      ContinuousAt (fun p : ℝ × X =>
        g.inner p.2 (D.connection (D.gradient (fun y => f (p.1,y))) p.2 (V p.2))
          (W p.2)) (t,x) := by
    have hd := Poincare.Manifold.contMDiffAt_mvfderiv_spatial (hf.smooth t ht x)
      hW.self_of_nhds
    have h₁ := Poincare.Manifold.contMDiffAt_mvfderiv_spatial hd hV.self_of_nhds
    have h₂ := Poincare.Manifold.contMDiffAt_mvfderiv_spatial (hf.smooth t ht x)
      (Filter.Eventually.self_of_nhds (connection_reg D hV hW))
    apply (h₁.sub h₂).continuousAt.congr
    filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds ht),
      continuousAt_snd.eventually hW] with p hp hw
    exact D.hessianOnFields_eq_inner_connection_gradient (hf.slice hp p.2)
      V (hw.mdifferentiableAt (by simp))
  intro V W hV hW
  exact (aux hV hW).add (aux (K.rotate_reg hV) (K.rotate_reg hW))

def perturbed (K : ParallelComplexStructure D) (f : ℝ × X → ℝ) (ε t : ℝ)
    (x : X) (v : TX x) :=
  (-1) * K.planeTrace (fun y => f (t,y)) x v - (2*ε) * speed f t x

def cutValues (K : ParallelComplexStructure D) (f : ℝ × X → ℝ) (ε a b : ℝ)
    (θ : X → ℝ) : Set ℝ :=
  {r | ∃ t ∈ Icc a b, ∃ x ∈ tsupport θ, ∃ v : TX x,
    g.inner x v v = 1 ∧ (t-a) * θ x * perturbed K f ε t x v = r}

theorem compact_cutValues (K : ParallelComplexStructure D) (hf : LogHeat D f)
    (ε : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    {θ : X → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ) :
    IsCompact (cutValues K f ε a b θ) := by
  apply IsSeqCompact.isCompact
  intro r hr
  unfold cutValues at hr
  simp only [Set.mem_ofPred_eq] at hr
  choose s hs y hy w hw he using hr
  obtain ⟨t,ht,φ,hφ,ht₀⟩ := isCompact_Icc.tendsto_subseq hs
  obtain ⟨x,hx,ψ,hψ,hx₀⟩ := hc.tendsto_subseq (fun i => hy (φ i))
  obtain ⟨v,τ,hv,hτ,hlim⟩ := space_time_unit_subseq g hx₀
    (ht₀.comp hψ.tendsto_atTop) (fun i => w (φ (ψ i))) (fun i => hw (φ (ψ i)))
  let ρ := φ ∘ ψ ∘ τ
  refine ⟨_, ⟨t,ht,x,hx,v,hv,rfl⟩, ρ,hφ.comp (hψ.comp hτ),?_⟩
  have hxt : Tendsto (y ∘ ρ) atTop (𝓝 x) := hx₀.comp hτ.tendsto_atTop
  have hst : Tendsto (s ∘ ρ) atTop (𝓝 t) :=
    ht₀.comp ((hψ.comp hτ).tendsto_atTop)
  have htpos := ha.trans_le ht.1
  have hd := (Poincare.Manifold.contMDiffAt_deriv_time (hf.smooth t htpos x)).continuousAt
  have htr : Tendsto (fun i => planePair K f (s (ρ i)) (y (ρ i)) (w (ρ i)) (w (ρ i)))
      atTop (𝓝 (planePair K f t x v v)) := hlim _ (planePair_joint K hf htpos x)
  rw [planePair_eq K hf htpos] at htr
  refine Tendsto.congr' ?_ (((hst.sub (tendsto_const_nhds (x := a))).mul
    ((hθ.tendsto x).comp hxt)).mul
    (((tendsto_const_nhds (x := (-1:ℝ))).mul htr).sub
      ((tendsto_const_nhds (x := 2 * ε)).mul (hd.tendsto.comp (hst.prodMk_nhds hxt)))))
  filter_upwards with i
  simp only [Function.comp_apply, planePair_eq K hf (ha.trans_le (hs _).1)]
  exact he _


end KahlerRigidity.ExtremalSplit
