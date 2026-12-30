import KahlerRigidity.VectorScalarLift

/-!
# Smooth approximation with a tested energy error

The residual is small in the weighted norm and against every weighted
Laplacian. The second error is measured in the energy norm of the test,
so no second derivatives of the approximating sequence need to be
controlled in the limit.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open UniformSpace PoincareMT.LeviCivitaData.Dirichlet
open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

set_option quotPrecheck false
local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
local notation "H" => EuclideanSpace ℝ (Fin m)
local notation "TX" => TangentSpace (𝓡 m)
local notation "TM" => (∀ x : X, TangentSpace (𝓡 m) x)
local notation "IT" => ((𝓡 m).prod (𝓡 m))

variable {V W A : ∀ x : X, TangentSpace (𝓡 m) x} {θ : X → ℝ} {x : X}


variable {Ω : Set X} {C : ℝ}

variable (B : MeasurableFrame g)

def Approximable (θ : X → ℝ) (V : TM) : Prop :=
  MemLp (B.weighted θ V) 2 g.volumeMeasure ∧
    ∀ ε : ℝ, 0 < ε → ∃ A : TM, ContMDiff Iᵣ IT ∞ (T% A) ∧ HasCompactSupport A ∧
      massPair g θ (V-A) (V-A) ≤ ε ∧
      ∀ W : TM, ContMDiff Iᵣ IT ∞ (T% W) → HasCompactSupport W →
        massPair g θ (V-A) (weightedLaplacian K θ W)^2 ≤ ε * dirPair K θ W W

theorem smooth_sub_mem (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : MemLp (B.weighted θ V) 2 g.volumeMeasure)
    (hA : ContMDiff Iᵣ IT ∞ (T% A)) (cA : HasCompactSupport A) :
    MemLp (B.weighted θ (V-A)) 2 g.volumeMeasure := by
  rw [B.weighted_sub]
  exact hV.sub (B.weighted_mem hθ.continuous hA cA)

include B in
theorem scalar_discrepancy (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    (hC : 0 ≤ C) (hi : ∀ x, g.inner x (V x) (V x) * Real.exp (-θ x) ≤ C)
    (u : H1Zero D Ω) (a : EnergyTest D Ω) :
    let U := (fun x => toL2 D Ω u x) • V
    let A := (a : X → ℝ) • V
    massPair g θ (U-A) (U-A) ≤ C * ‖(a : H1Zero D Ω) - u‖^2 := by
  let U := (fun x => toL2 D Ω u x) • V
  let A := (a : X → ℝ) • V
  have hu := coefficient_mem B hθ hV cV hi (Lp.memLp (toL2 D Ω u))
  have ha := coefficient_mem B hθ hV cV hi a.memLp
  have hm : MemLp (B.weighted θ (U-A)) 2 g.volumeMeasure := by
    rw [B.weighted_sub]
    exact hu.sub ha
  obtain ⟨hi',he⟩ := UniformWeight.discrepancy_bound a u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hC)
  rw [← integral_const_mul]
  refine integral_mono (weighted_integrable B hm hm) (hi'.const_mul _) ?_
  intro x
  change g.inner x (toL2 D Ω u x • V x - a x • V x)
    (toL2 D Ω u x • V x - a x • V x) * _ ≤ C * (a x - toL2 D Ω u x)^2
  rw [← sub_smul]
  simp only [map_smul,smul_apply,smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (hi x) (sq_nonneg (a x - toL2 D Ω u x))
  linarith only [hh]

theorem scalar_approximable [PreconnectedSpace X] (hθ : ContMDiff Iᵣ R ∞ θ)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (cV : HasCompactSupport V)
    (u : H1Zero D Ω) : Approximable K B θ ((fun x => toL2 D Ω u x) • V) := by
  obtain ⟨C,hC,hi,he⟩ := coefficient_bound K hθ hV cV
  refine ⟨coefficient_mem B hθ hV cV hi (Lp.memLp _),?_⟩
  intro ε hε
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (Completion.denseRange_coe u)
    (Real.sqrt (ε/(4*C))) (by positivity)
  rw [dist_eq_norm] at ha
  have hd : 4*C*‖u - (a:H1Zero D Ω)‖^2 ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Real.lt_sqrt (norm_nonneg _) |>.mp ha).le
  let A := (a : X → ℝ) • V
  have hs : ContMDiff Iᵣ IT ∞ (T% A) := fun x => (a.smooth x).smul_section (hV x)
  have ca : HasCompactSupport A :=
    HasCompactSupport.of_support_subset_isCompact cV.isCompact fun x hx =>
      subset_tsupport V fun hz => hx (by change a x • V x = 0; rw [hz,smul_zero])
  refine ⟨A,hs,ca,(scalar_discrepancy B hθ hV cV hC.le hi u a).trans ?_,?_⟩
  · rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ 4*C) (sq_nonneg _)).trans hd
  intro W hW cW
  refine le_trans (le_of_eq ?_) ((scalar_test_pair K hθ hV cV hC.le hi he
    (u - (a:H1Zero D Ω)) hW cW).trans (mul_le_mul_of_nonneg_right hd
      (dirPair_nonneg K θ W)))
  congr 1
  rw [map_sub,toL2_coe]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (toL2 D Ω u) (testToL2 D Ω a),a.memLp.coeFn_toLp]
    with x hx ha'
  have hh : (testToL2 D Ω a) x = a x := ha'
  change g.inner x (toL2 D Ω u x • V x - a x • V x) _ * _ =
    g.inner x (((toL2 D Ω u - testToL2 D Ω a) x) • V x) _ * _
  rw [hx,Pi.sub_apply,hh,sub_smul]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
