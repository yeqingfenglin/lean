import CheegerColding.SmallPacking
import CheegerColding.FlatPacking

/-!
# Dimension reduction by packing cone vertices

On a quantitative stratum a moving blow-up cannot carry the next
Euclidean factor. Each marked point and the center become vertices.
The Euclidean packing bound on the spine then applies to the marks.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT RiemannianMetric

variable {m : ℕ} {k : ℕ → ℝ} {K : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o z : Y} {μ : Measure Y} {L : PointedLimit o X p}
  {N j l : ℕ} {t : ℝ}

theorem SmallPacking.rank_bound (S : SmallPacking (m+1) N μ (flatBad (l+1) j Y) t)
    (ht : t ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).volume) μ) : (N:ℝ) ≤ (4/t)^l := by
  obtain ⟨φ,T,d,v,hφ,hT,⟨r,hr,Q⟩,he⟩ :=
    L.moving_blowup M hk S.center S.scale S.bound S.vanishes
  let _ := hT
  change r = S.scale ∘ φ at he
  subst r
  let u (i : ℕ) (a : Fin N) : Rescaling Y (S.scale (φ i)) := ⟨S.mark (φ i) a⟩
  have hu (i : ℕ) (a : Fin N) : dist (u i a) (⟨S.center (φ i)⟩) ≤ 1 :=
    (div_le_one (S.scale _).property).mpr (S.close _ _)
  obtain ⟨ψ,f,hψ,hf⟩ := Q.finite_marks zero_lt_one u hu
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  let A : MovingBlowup (S.center ∘ σ) v :=
    ⟨S.scale ∘ σ,S.vanishes.comp hσ.tendsto_atTop,Q.subseq hψ⟩
  obtain ⟨hc,huv⟩ := S.volumes σ hσ
  have hv : RadialCone v :=
    A.vertex hm M hk H S.positive hc (by simp [A.limit.base])
  have hno : ¬HasFlat (l+1) v := A.no_flat (j := j) (fun i => S.mem (σ i))
  have hb : Tendsto (fun i => dist (⟨S.center (σ i)⟩ : Rescaling Y (S.scale (σ i)))
      (A.limit.sample i v)) atTop (𝓝 0) := by
    simp only [A.limit.base,Function.comp_apply,dist_self]
    exact tendsto_const_nhds
  refine (A.splits L hm M hk).pack_vertices hv hno ht f
    (fun a => A.vertex hm M hk H S.positive (huv a) (hf a)) ?_ ?_
  · intro a
    apply le_of_tendsto (A.limit.dist_of_marks (u := fun i => u (ψ i) a) (hf a) hb)
    exact Eventually.of_forall fun i => hu _ _
  · intro a b hab
    apply ge_of_tendsto (A.limit.dist_of_marks (u := fun i => u (ψ i) a)
      (v := fun i => u (ψ i) b) (hf a) (hf b))
    exact Eventually.of_forall fun i =>
      (le_div_iff₀ (S.scale _).property).mpr (S.apart (σ i) a b hab).le

end CheegerColding