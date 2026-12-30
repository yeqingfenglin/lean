import CheegerColding.HarmonicFrame
import CheegerColding.GramInverse
import Applications.ConePotentialBasic

/-!
# Almost orthonormal gradient families

The functions may be translated independently by constants. At any
scale, the total mean Gram error must be bounded below when the
number of functions exceeds the real dimension.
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



structure Frame (D : LeviCivitaData g) (q : X) (R δ : ℝ) {k : ℕ} (b : Fin k → X → ℝ) : Prop where
  smooth : ∀ i, ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ (b i)
  gradient : ∀ i, ∀ y ∈ ball q R, g.tangentNorm y (D.gradient (b i) y) ≤ 2
  hessianMean : ∀ i, MeanBound g.volumeMeasure (ball q R) (hessianSq D (b i)) (δ/R^2)
  gramMean : ∀ i j, MeanBound g.volumeMeasure (ball q R)
    (fun y => |gramField D b y i j - gramUnit k i j|) δ

theorem Frame.empty (D : LeviCivitaData g) (q : X) (R δ : ℝ) (b : Fin 0 → X → ℝ) :
    Frame D q R δ b :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Frame.weaken (h : Frame D q R δ b) (hle : δ ≤ ε) : Frame D q R ε b :=
  ⟨h.smooth,h.gradient,
    fun i => (h.hessianMean i).weaken (div_le_div_of_nonneg_right hle (sq_nonneg _)),
    fun i j => (h.gramMean i j).weaken hle⟩

variable [ConnectedSpace X]

theorem Frame.rank_le (h : Frame D q R δ b) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hR : 0 < R) (hδ : (k:ℝ) * ((k:ℝ) * δ) < 1/2) :
    k ≤ m+1 := by
  cases k with
  | zero => omega
  | succ k =>
    let : Bundle.RiemannianBundle (TangentSpace Iᵣ : X → Type _) := ⟨g.toRiemannianMetric⟩
    let H (y : X) := ∑ j, ∑ i, |gramField D b y i j - gramUnit (k+1) i j|
    have hH : MeanBound g.volumeMeasure (ball q R) H
        ((↑(k+1:ℕ) : ℝ) * ((↑(k+1:ℕ) : ℝ) * δ)) := by
      simpa only [Fintype.card_fin] using MeanBound.sum fun j =>
        MeanBound.sum fun i => h.gramMean i j
    have hx : ∃ y ∈ ball q R, H y ≤ 1/2 := by
      by_contra! hn
      have hfin := KahlerRigidity.CheegerColding.volume_ball_ne_top hc hd q R hR
      have hp : 0 < g.volumeMeasure.real (ball q R) := ENNReal.toReal_pos
        (KahlerRigidity.CheegerColding.volume_ball_pos q R hR).ne' hfin
      have hlow := hH.mono measurableSet_ball (integrableOn_const (C := (1:ℝ)/2) hfin)
        (fun y hy => (hn y hy).le)
      have hh := hlow.le
      rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
      exact (mul_lt_mul_of_pos_right hδ hp).not_ge hh
    obtain ⟨y,hy,hE⟩ := hx
    let v (i : Fin (k+1)) := D.gradient (b i) y
    have hi : LinearIndependent ℝ v :=
      gram_independent (show gramError v ≤ 1/2 from hE)
        (M := 2) (fun i => h.gradient i y hy)
    let : FiniteDimensional ℝ (T y) := inferInstanceAs (FiniteDimensional ℝ E)
    have hr := hi.fintype_card_le_finrank
    have he : Module.finrank ℝ (T y) = m+1 := by
      change Module.finrank ℝ E = _
      simp
    rwa [Fintype.card_fin,he] at hr

end CheegerColding.ConePotential
