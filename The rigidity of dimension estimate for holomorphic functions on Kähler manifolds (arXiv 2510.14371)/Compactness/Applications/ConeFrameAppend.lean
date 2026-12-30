import Applications.ConeFrameBall

/-!
# Restriction and extension of frames
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "E" => EuclideanSpace ℝ (Fin (m+1))



theorem Frame.restrict (h : Frame D q R δ b) (hδ : 0 ≤ δ)
    (hs : 0 < s) (hsR : s ≤ R) (hsub : ball x s ⊆ ball q R)
    {L : ℝ} (hv : g.volumeMeasure.real (ball q R) ≤ L * g.volumeMeasure.real (ball x s))
    (hL : 0 ≤ L) (hε : δ*L ≤ ε) : Frame D x s ε b where
  smooth := h.smooth
  gradient := fun i y hy => h.gradient i y (hsub hy)
  hessianMean := by
    intro i
    apply (frame_restrict (h.hessianMean i) (hessianSq_nonneg D _) (by positivity) hsub hv).weaken
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hε (sq_nonneg R)).trans
      (div_le_div_of_nonneg_left ((mul_nonneg hδ hL).trans hε) (sq_pos_of_pos hs)
        (pow_le_pow_left₀ hs.le hsR 2))
  gramMean := fun i j =>
    (frame_restrict (h.gramMean i j) (fun _ => abs_nonneg _) hδ hsub hv).weaken hε

theorem Frame.snoc (h : Frame D q R δ b) {f : X → ℝ}
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ f)
    (hg : ∀ y ∈ ball q R, g.tangentNorm y (D.gradient f y) ≤ 2)
    (hh : MeanBound g.volumeMeasure (ball q R) (hessianSq D f) (δ/R^2))
    (hs : MeanBound g.volumeMeasure (ball q R)
      (fun y => |g.inner y (D.gradient f y) (D.gradient f y) - 1|) δ)
    (hc : ∀ i, MeanBound g.volumeMeasure (ball q R)
      (fun y => |g.inner y (D.gradient (b i) y) (D.gradient f y)|) δ) :
    Frame D q R δ (Fin.snoc b f) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hf
    · simpa using h.smooth j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hg
    · simpa using h.gradient j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hh
    · simpa using h.hessianMean j
  · intro i j
    revert j
    refine Fin.lastCases ?_ (fun r => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa [gramField,gramUnit] using hs
      · simp only [gramField,gramUnit,Fin.snoc_last,Fin.snoc_castSucc,
          if_neg (Ne.symm (Fin.castSucc_ne_last l)),sub_zero]
        simp_rw [g.symm _ (D.gradient f _)]
        exact hc l
    · intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa [gramField,gramUnit] using hc r
      · simpa [gramField,gramUnit] using h.gramMean r l

end CheegerColding.ConePotential
