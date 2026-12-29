import CheegerColding.PoleRelation
import CheegerColding.RadialExtension

/-!
# Distance frames with extendible poles

Only distance differences based at the center are tested. Each pair
is compared with one more unit direction, with the coefficient chosen
by the Euclidean cosine law.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

variable {Y : Type*} [MetricSpace Y] {j n : ℕ} {K ε R r : ℝ} {z : Y}

structure DistanceFrame (j : ℕ) (Y : Type*) where
  axis : Fin j → Y
  pair : Fin j → Fin j → Y
  coeff : Fin j → Fin j → ℝ
  nonneg : ∀ i l, 0 ≤ coeff i l
  bound : ∀ i l, coeff i l ≤ 2
  square : ∀ i l, (coeff i l)^2 = 2 + 2 * (if i = l then 1 else 0)

def InteriorTo (a x : Y) : Prop := x ≠ a ∧ ExtendibleFrom a x

namespace DistanceFrame

variable (F : DistanceFrame j Y)

def relation (i l : Fin j) := poleRelation (F.axis i) (F.axis l) (F.pair i l) (F.coeff i l)

def Accurate (ε : ℝ) (x : Y) : Prop :=
  (∀ i, InteriorTo (F.axis i) x) ∧ (∀ i l, InteriorTo (F.pair i l) x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ i l, ∀ y, dist x y < r →
      |F.relation i l x - F.relation i l y| ≤ ε * dist x y

variable [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ]

theorem measure_inaccurate (h : CompactRadialComparison n K μ) (hr : 0 < r)
    (ha : ∀ i, R ≤ dist (F.axis i) z) (hb : ∀ i l, R ≤ dist (F.pair i l) z)
    {C : ℝ≥0∞}
    (he : ∀ i l, μ (slopeBad z R r ε 0 (F.relation i l)) ≤ C) :
    μ {x | x ∈ ball z R ∧ ¬F.Accurate ε x} ≤ (j:ℝ≥0∞) * (j*C) := by
  let S (i l : Fin j) := slopeBad z R r ε 0 (F.relation i l)
  have hs : {x | x ∈ ball z R ∧ ¬F.Accurate ε x} ≤ᵐ[μ] ⋃ i, ⋃ l, S i l := by
    filter_upwards [ae_all_iff.mpr fun i => h.ae_extendible (F.axis i),
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun l => h.ae_extendible (F.pair i l)]
        with x h₁ h₂ hx
    by_contra hn
    apply hx.2
    have h₃ (i) : x ≠ F.axis i := fun h' => (mem_ball.mp hx.1).not_ge (h'.symm ▸ ha i)
    have h₄ (i l) : x ≠ F.pair i l := fun h' => (mem_ball.mp hx.1).not_ge (h'.symm ▸ hb i l)
    refine ⟨fun i => ⟨h₃ i,h₁ i (h₃ i)⟩,fun i l => ⟨h₄ i l,h₂ i l (h₄ i l)⟩,r,hr,?_⟩
    intro i l y hy
    by_contra! h'
    exact hn (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,hx.1,y,hy,by rwa [add_zero]⟩⟩)
  apply ((measure_mono_ae hs).trans (measure_iUnion_fintype_le μ _)).trans
  calc
    _ ≤ ∑ _i : Fin j, ∑ _l : Fin j, C := by
      apply Finset.sum_le_sum
      intro i _
      exact (measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun l _ => he i l)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end DistanceFrame

end CheegerColding
