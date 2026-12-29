import CheegerColding.RadialExtension
import CheegerColding.TangentSplitting
import CheegerColding.RenormalizedVolume

/-!
# A line through the vertex of almost every tangent

The same conull set works for all choices of scales and tangent
realizations. It works for collapsed spaces with renormalized volume
and for ordinary volume limits. We exclude the one-point limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

theorem HasRadialComparison.mono {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {n : ℕ} {k K : ℝ} {μ : Measure Y} (h : HasRadialComparison n k μ) (hk : k ≤ K) :
    HasRadialComparison n K μ := by
  intro p R t hR ht ht₁ A B hA hB ha hb
  apply (h p hR ht ht₁ hA hB ha hb).trans
  have ht' := sub_nonneg.mpr ht₁
  unfold contractionFactor
  gcongr

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Y} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i} {L : PointedLimit o X p} [ProperSpace Y]
  {m : ℕ} {k : ℕ → ℝ} {K : ℝ} {μ : Measure Y}

theorem MeasuredLimit.normalized_radial (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K)
    (H : MeasuredLimit L (fun i => (M i).normalizedVolume (p i)) μ) :
    CompactRadialComparison (m+1) K μ := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  exact H.radial_contraction tendsto_const_nhds
    (Eventually.of_forall fun i => ((M i).radial_comparison.mono (hk i)).smul _)

theorem MeasuredLimit.ordinary_radial (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K) (H : MeasuredLimit L (fun i => (M i).volume) μ) :
    CompactRadialComparison (m+1) K μ := by
  let _ : ∀ i, ProperSpace (X i) := fun i => (M i).proper
  exact H.radial_contraction tendsto_const_nhds
    (Eventually.of_forall fun i => (M i).radial_comparison.mono (hk i))

variable [Nontrivial Y]

theorem CompactRadialComparison.ae_between [IsFiniteMeasureOnCompacts μ] {n : ℕ}
    (h : CompactRadialComparison n K μ) :
    ∀ᵐ x ∂μ, ∃ a b : Y, a ≠ x ∧ b ≠ x ∧ dist a x + dist x b = dist a b := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne Y
  filter_upwards [h.ae_extendible a,h.ae_extendible b] with x ha hb
  by_cases hx : x = a
  · subst x
    obtain ⟨c,hc,h⟩ := hb hab
    exact ⟨b,c,hab.symm,hc,h⟩
  obtain ⟨c,hc,h⟩ := ha hx
  exact ⟨a,c,Ne.symm hx,hc,h⟩

universe v

omit [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] in
theorem PointedLimit.ae_tangent_splitting [IsFiniteMeasureOnCompacts μ]
    (L : PointedLimit o X p) (hm : 0 < m) (M : ∀ i, RicciModel m (k i) (X i))
    (hk : ∀ i, k i ≤ K) (h : CompactRadialComparison (m+1) K μ) :
    ∀ᵐ x ∂μ, ∀ (T : Type v) [MetricSpace T] [ProperSpace T] (v : T),
      TangentAt x v → ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v ∧
        ∃ e : T ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
          (∀ y, (e y).fst = busemann γ y) ∧
          ∀ w : ZeroLevel (busemann γ), e w.val = WithLp.toLp 2 (0,w) := by
  filter_upwards [h.ae_between] with x hx
  obtain ⟨a,b,ha,hb,hd⟩ := hx
  intro T _ _ v A
  exact A.splitting_of_between L hm M hk ha hb hd

theorem PointedLimit.renormalized_splitting (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : ∀ i, k i ≤ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Y) (hφ : StrictMono φ),
      Nonempty (MeasuredLimit (L.subseq hφ) (fun i => (M (φ i)).normalizedVolume (p (φ i))) μ) ∧
      μ.Regular ∧ μ.IsOpenPosMeasure ∧ μ (ball o 1) = 1 ∧
      CompactRadialComparison (m+1) K μ ∧
      ∀ᵐ x ∂μ, ∀ (T : Type v) [MetricSpace T] [ProperSpace T] (v : T),
        TangentAt x v → ∃ γ : ℝ → T, Isometry γ ∧ γ 0 = v ∧
          ∃ e : T ≃ᵢ WithLp 2 (ℝ × ZeroLevel (busemann γ)),
            (∀ y, (e y).fst = busemann γ y) ∧
            ∀ w : ZeroLevel (busemann γ), e w.val = WithLp.toLp 2 (0,w) := by
  obtain ⟨φ,μ,hφ,⟨H⟩,hreg,hpos,h₁,_⟩ := L.renormalized_volume M hk
  let _ := hreg
  have hrad := H.normalized_radial (fun i => M (φ i)) (fun i => hk _)
  exact ⟨φ,μ,hφ,⟨H⟩,hreg,hpos,h₁,hrad,L.ae_tangent_splitting hm M hk hrad⟩

end CheegerColding
