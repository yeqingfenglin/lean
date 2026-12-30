import KahlerRigidity.DivisionReplacement

/-!
# Harmonic comparison on metric balls
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 940000

open PoincareMT PoincareMT.LeviCivitaData.Dirichlet
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Bundle Topology InnerProductSpace NNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure.Division

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} {Ω : Set X}

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)


variable [ConnectedSpace X] [NoncompactSpace X] [ProperSpace X]

theorem ball_comparison (hm : 0 < m) (hc : MetricComplete g) (p : X)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {q v : X → ℝ}
    (hq : ContMDiff Iᵣ R ∞ q) (hv : ContMDiff Iᵣ R ∞ v)
    (hlq : ∀ z, 0 ≤ D.laplacian q z) (hlv : ∀ z, 0 ≤ D.laplacian v z)
    (hb : ∀ z, dist p z ≤ 4*r → q z + v z ≤ M) :
    ∃ u : X → ℝ, ContMDiffOn Iᵣ R ∞ u (ball p (2*r)) ∧
      (∀ z ∈ ball p (2*r), D.laplacian u z = 0) ∧
      (∀ z ∈ ball p (2*r), q z ≤ u z) ∧ (∀ z ∈ ball p (2*r), u z + v z ≤ M) := by
  let Ω := ball p (2*r)
  let W := ball p (4*r)
  have ho : IsOpen Ω := isOpen_ball
  have hw : IsOpen W := isOpen_ball
  have hcΩ : IsCompact (closure Ω) :=
    (isCompact_closedBall p _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hi : closure Ω ⊆ W :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  obtain ⟨χ,hzero,hone,hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed
    Iᵣ (n := ⊤) hw.isClosed_compl isClosed_closure (disjoint_compl_left_iff.mpr hi)
  have cχ : HasCompactSupport (χ : X → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (4*r))
      fun z hz => by_contradiction fun hn => hz (hzero (fun h => hn (ball_subset_closedBall h)))
  let Q : EnergyTest D univ := ⟨fun x => χ x * q x,χ.contMDiff.mul hq,
    cχ.mul_right,subset_univ _⟩
  let B : EnergyTest D univ := ⟨fun x => χ x * (q x+v x),χ.contMDiff.mul (hq.add hv),
    cχ.mul_right,subset_univ _⟩
  have eq (z : X) (hz : z ∈ Ω) : (Q : X → ℝ) =ᶠ[𝓝 z] q := by
    filter_upwards [ho.mem_nhds hz] with w hw'
    change χ w * q w = _
    rw [hone (subset_closure hw'),Pi.one_apply,one_mul]
  have eb (z : X) (hz : z ∈ Ω) : (B : X → ℝ) =ᶠ[𝓝 z] fun w => q w + v w := by
    filter_upwards [ho.mem_nhds hz] with w hw'
    change χ w * (q w + v w) = _
    rw [hone (subset_closure hw'),Pi.one_apply,one_mul]
  have hQ (z : X) (hz : z ∈ Ω) : 0 ≤ D.laplacian Q z := by
    rw [D.laplacian_eq_of_eventuallyEq (eq z hz)]
    exact hlq z
  have hB (z : X) (hz : z ∈ Ω) : D.laplacian Q z ≤ D.laplacian B z := by
    rw [D.laplacian_eq_of_eventuallyEq (eq z hz), D.laplacian_eq_of_eventuallyEq (eb z hz),
      D.laplacian_add hq hv]
    exact le_add_of_nonneg_right (hlv z)
  have hmax (z : X) : B z ≤ M := by
    change χ z * (q z + v z) ≤ M
    by_cases hz : z ∈ W
    · have hd : dist p z ≤ 4*r := (dist_comm _ _).trans_le (mem_ball.mp hz).le
      exact (mul_le_mul_of_nonneg_left (hb z hd) (hχ z).1).trans
        (mul_le_of_le_one_left hM (hχ z).2)
    · rw [hzero hz,Pi.zero_apply,zero_mul]
      exact hM
  obtain ⟨P,hP₀,hP⟩ := test_poincare D hm hc ho hcΩ
  obtain ⟨u,hu,hl,hlow,hupp⟩ := test_comparison hm ho hP₀ hP Q B hQ hB hmax
  refine ⟨u,hu,hl,fun z hz => (eq z hz).eq_of_nhds.symm.trans_le (hlow z hz),fun z hz => ?_⟩
  have h := hupp z hz
  rw [(eb z hz).eq_of_nhds,(eq z hz).eq_of_nhds,add_sub_cancel_left] at h
  exact h

end KahlerRigidity.Liu.ParallelComplexStructure.Division
