import KahlerRigidity.RealInverse
import KahlerRigidity.GlobalPole
import KahlerRigidity.RichbergGeometry

/-!
# Simultaneous logarithmic poles on a finite set

The regularized potentials agree with a fixed multiple of the strict
background away from the chosen neighborhoods. All parameters used
in polynomial growth bounds are independent of the smoothing radius.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 920000
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle ComplexConjugate InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight

open KahlerRigidity.Richberg

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "E" => (Fin n → ℂ)
local notation "Iₙ" => 𝓘(ℂ, E)


local notation "R" => 𝓘(ℝ, ℝ)

theorem simultaneous_poles
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {W : X → ℝ} (hW : ContMDiff Iᵣ R ∞ W)
    (ht : ∀ x v, v ≠ 0 → 0 < K.planeTrace W x v)
    (k : ℕ) {S U : Set X} (hS : S.Finite) (ho : IsOpen U) (hs : S ⊆ U) :
    ∃ (a b : ℝ) (φ : ℝ → X → ℝ), 0 < a ∧
      (∀ r ∈ Ioc (0:ℝ) 1, ContMDiff Iᵣ R ∞ (φ r) ∧
        (∀ x v, K.planeTrace W x v ≤ K.planeTrace (φ r) x v) ∧
        (∀ x ∉ U, φ r x = a * W x) ∧ (∀ x, φ r x ≤ a * W x + b)) ∧
      ∀ q ∈ S, ∃ L : ℝ, 0 < L ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∀ x ∈ ball q (4*r), φ r x ≤ a * W x + b + k * Real.log (L * r^2) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,0,fun _ => W,zero_lt_one,fun _ _ =>
      ⟨hW,fun _ _ => le_rfl,fun _ _ => (one_mul _).symm,fun _ => by simp⟩,
      fun _ h => False.elim h⟩
  | @insert q S _ _ ih =>
    obtain ⟨a,b,φ,ha',hφ,hp⟩ := ih (fun _ h => hs (mem_insert_of_mem _ h))
    obtain ⟨B,C,hB,hC,ρ,hρ,L,hL⟩ := K.exists_global_pole ha (K.realInverseCharts ha hdim)
      hc hd hW ht q ho (hs (mem_insert _ _))
    let P := fun r y => B * W y + L (r^2) y
    let Φ := fun r y => φ r y + (k : ℝ) * P r y
    have he (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) :=
      hL (r^2) ⟨sq_pos_of_pos hr.1,pow_le_one₀ hr.1.le hr.2⟩
    have hnear : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
        with r hr hr'
      exact ⟨hr,le_of_lt hr'⟩
    have hk : 0 ≤ (k:ℝ) := by positivity
    refine ⟨a+k*B,b+k*C,Φ,by positivity,?_,?_⟩
    · intro r hr
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hφ r hr
      obtain ⟨hsL,hb,hz,hpsh,_⟩ := he r hr
      have hsP : ContMDiff Iᵣ R ∞ (P r) := (contMDiff_const.mul hW).add hsL
      have hsc : ContMDiff Iᵣ R ∞ (fun y => (k : ℝ) * P r y) := contMDiff_const.mul hsP
      refine ⟨h₁.add hsc,fun x v => ?_,fun x hx => ?_,fun x => ?_⟩
      · change _ ≤ K.planeTrace (fun y => φ r y + (k : ℝ) * P r y) x v
        rw [K.planeTrace_add (Eventually.of_forall h₁) (Eventually.of_forall hsc),planeTrace_scale]
        exact (h₂ x v).trans (le_add_of_nonneg_right (mul_nonneg hk (hpsh x v)))
      · unfold Φ P
        rw [h₃ x hx,hz x hx]
        ring
      · unfold Φ P
        linarith only [h₄ x,mul_le_mul_of_nonneg_left (hb x) hk]
    · intro z hz
      rcases mem_insert_iff.mp hz with rfl|hz
      · refine ⟨1+16*C,by positivity,?_⟩
        filter_upwards [hnear,nhdsWithin_le_nhds
          (gt_mem_nhds (by positivity : 0 < ρ/4))] with r hr hδ
        intro x hx
        have hdist := mem_ball.mp hx
        have hxρ : x ∈ ball z ρ := mem_ball.mpr (by change r < ρ/4 at hδ; linarith)
        have hlog := (he r hr).2.2.2.2.1 x hxρ
        have hsquare : dist x z ^ 2 ≤ 16 * r^2 := by
          exact (pow_le_pow_left₀ dist_nonneg hdist.le 2).trans_eq (by ring)
        have hlt := hr.1
        have hle := hlog.trans (Real.log_le_log (by positivity)
          (show r^2+C*dist x z^2 ≤ (1+16*C)*r^2 from by
            linarith only [mul_le_mul_of_nonneg_left hsquare hC.le]))
        unfold Φ P
        linarith only [(hφ r hr).2.2.2 x,mul_le_mul_of_nonneg_left hle hk,mul_nonneg hk hC.le]
      · obtain ⟨T,hT,hsT⟩ := hp z hz
        refine ⟨T,hT,?_⟩
        filter_upwards [hnear,hsT] with r hr ht'
        intro x hx
        unfold Φ P
        linarith only [ht' x hx,mul_le_mul_of_nonneg_left ((he r hr).2.1 x) hk]

end KahlerRigidity.Liu.ParallelComplexStructure.UniformWeight
