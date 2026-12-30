import KahlerRigidity.ExtremalSplitEuler

/-!
# Compact maxima of tensor evaluations over the closed unit disk bundle

The local-frame extraction is simultaneous for an arbitrary finite tuple
of moving inputs. In particular it works for the squared evaluation of
the jet that will be tested at an extremum.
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

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y


open Bundle Manifold

variable {x : X} {k : ℕ}

private theorem tensor_limit {y : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    {w : (i : ℕ) → Fin k → TX (y i)} {v : Fin k → TX x}
    {ι : Type*} [Fintype ι] (E : ι → ((z : X) → TX z)) (hE : ∀ j, SmoothField (E j) x)
    {c : ℕ → Fin k → ι → ℝ} {d : Fin k → ι → ℝ}
    (hc : ∀ r j, Tendsto (fun i => c i r j) atTop (𝓝 (d r j)))
    (hw : ∀ᶠ i in atTop, w i = fun r => ∑ j, c i r j • E j (y i))
    (hv : v = fun r => ∑ j, d r j • E j x)
    {T : CovariantTensorEvaluation m X k} (hT : IsSmoothCovariantTensor T) :
    Tendsto (fun i => T (y i) (w i)) atTop (𝓝 (T x v)) := by
  have he (z : X) (a : Fin k → ι → ℝ) :
      T z (fun r => ∑ j, a r j • E j z) =
        ∑ b : Fin k → ι, (∏ r, a r (b r)) * T z (fun r => E (b r) z) := by
    obtain ⟨A,hA⟩ := hT.1 z
    simp only [hA,A.map_sum,A.map_smul_univ,smul_eq_mul]
  have ht (b : Fin k → ι) : ContinuousAt (fun z => T z (fun r => E (b r) z)) x :=
    (hT.contMDiffAt_apply (X := fun r => E (b r)) (x := x)
      (fun r => (hE (b r)).self_of_nhds)).continuousAt
  rw [hv,he]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun b _ =>
    (tendsto_finsetProd _ (fun r _ => hc r (b r))).mul ((ht b).tendsto.comp hy))
  filter_upwards [hw] with i hi
  rw [hi,he]
  rfl

open private field_expansion_limit from KahlerRigidity.ExtremalSplitSpacetime

theorem disk_subseq (g : RiemannianMetric m X)
    {y : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    (w : (i : ℕ) → Fin k → TX (y i)) (hw : ∀ i r, g.inner (y i) (w i r) (w i r) ≤ 1) :
    ∃ (v : Fin k → TX x) (φ : ℕ → ℕ), (∀ r, g.inner x (v r) (v r) ≤ 1) ∧ StrictMono φ ∧
      ∀ T : CovariantTensorEvaluation m X k, IsSmoothCovariantTensor T →
        Tendsto (fun i => T (y (φ i)) (w (φ i))) atTop (𝓝 (T x v)) := by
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
  let u := fun i r => L (y i) (w i r)
  have hbd : ∀ᶠ i in atTop, u i ∈ Metric.closedBall (0 : Fin k → TX x) 2 := by
    filter_upwards [hy.eventually hL] with i hi
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro r
    have hwi : ‖w i r‖ ≤ 1 := by
      change Real.sqrt (g.inner (y i) (w i r) (w i r)) ≤ 1
      exact (Real.sqrt_le_sqrt (hw i r)).trans_eq Real.sqrt_one
    exact ((L (y i)).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hwi).trans hi.le)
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
      fun r => ∑ j, b.repr (u (φ i) r) j • E j (y (φ i)) := by
    filter_upwards [hyt.eventually (e.open_baseSet.mem_nhds hx)] with i hi
    change y (φ i) ∈ e.baseSet at hi
    have hR (j : ι) : E j (y (φ i)) = Linv (y (φ i)) (b j) := by
      simp only [Linv, ContinuousLinearMap.comp_apply, E, FiberBundle.extend]
      rw [e.symmL_apply hi, Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    funext r
    simp_rw [hR, ← map_smul, ← map_sum, OrthonormalBasis.sum_repr]
    simp only [Linv, u, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hi]
  have hv : v = fun r => ∑ j, b.repr (v r) j • E j x := by
    funext r
    simp only [E,FiberBundle.extend_apply_self,OrthonormalBasis.sum_repr]
  have hc (r : Fin k) (j : ι) : Tendsto (fun i => b.repr (u (φ i) r) j)
      atTop (𝓝 (b.repr (v r) j)) := by
    simp only [OrthonormalBasis.repr_apply_apply]
    exact tendsto_const_nhds.inner (tendsto_pi_nhds.mp ht r)
  refine ⟨v,φ,?_,hφ,fun T hT => tensor_limit (w := fun i => w (φ i)) hyt E hE hc he hv hT⟩
  intro r
  have hl : Tendsto (fun i => g.inner (y (φ i)) (w (φ i) r) (w (φ i) r))
      atTop (𝓝 (g.inner x (v r) (v r))) :=
    field_expansion_limit (w := fun i => w (φ i) r) hyt E hE (hc r)
      (he.mono fun _ e' => congrFun e' r) (congrFun hv r) (tendsto_const_nhds (x := (0:ℝ)))
      (fun _ => metricPair g) (fun V W hV hW => by
        have hd : ContinuousAt (Prod.snd : ℝ × X → X) (0,x) := continuousAt_snd
        exact (metricPair_reg g x V W hV hW).tendsto.comp hd.tendsto)
  exact le_of_tendsto hl (Eventually.of_forall fun i => hw (φ i) r)

theorem compact_evaluations (g : RiemannianMetric m X)
    {T : CovariantTensorEvaluation m X k} (hT : IsSmoothCovariantTensor T)
    {s : Set X} (hs : IsCompact s) :
    IsCompact {r : ℝ | ∃ x ∈ s, ∃ v : Fin k → TX x,
      (∀ j, g.inner x (v j) (v j) ≤ 1) ∧ T x v ^ 2 = r} := by
  apply IsSeqCompact.isCompact
  intro r hr
  simp only [mem_ofPred_eq] at hr
  choose y hy w hw he using hr
  obtain ⟨z,hz,φ,hφ,hz₀⟩ := hs.tendsto_subseq hy
  obtain ⟨v,ψ,hv,hψ,hlim⟩ := disk_subseq g hz₀ (fun i => w (φ i)) (fun i => hw (φ i))
  refine ⟨_,⟨z,hz,v,hv,rfl⟩,φ ∘ ψ,hφ.comp hψ,?_⟩
  exact ((hlim T hT).pow 2).congr' (Eventually.of_forall fun i => he (φ (ψ i)))

theorem disk_nonzero (g : RiemannianMetric m X)
    {T : CovariantTensorEvaluation m X k} (hT : IsSmoothCovariantTensor T)
    {v : Fin k → TX x} (hne : T x v ≠ 0) :
    ∃ w : Fin k → TX x, (∀ i, g.inner x (w i) (w i) ≤ 1) ∧ 0 < T x w ^ 2 := by
  let a := fun i => (Real.sqrt (g.inner x (v i) (v i)) + 1)⁻¹
  have ha (i) : 0 < a i := by unfold a; positivity
  refine ⟨fun i => a i • v i,fun i => ?_,?_⟩
  · simp only [map_smul,smul_apply,smul_eq_mul]
    have hp := Real.sqrt_nonneg (g.inner x (v i) (v i))
    have hq := Real.sq_sqrt (inner_nonneg g x (v i))
    unfold a
    field_simp
    nlinarith
  · obtain ⟨A,hA⟩ := hT.1 x
    rw [hA,A.map_smul_univ,smul_eq_mul,← hA]
    exact sq_pos_of_ne_zero (mul_ne_zero (Finset.prod_pos (fun j _ => ha j)).ne' hne)

end KahlerRigidity.ExtremalSplit
