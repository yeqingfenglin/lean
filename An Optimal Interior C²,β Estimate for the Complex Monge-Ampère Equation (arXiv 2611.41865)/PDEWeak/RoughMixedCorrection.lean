import PDEWeak.RoughMixedBall
import PDEWeak.LLZScaleBT

/-!
# Uniformly vanishing corrections on the physical domain

Scale the unit-ball construction by the complex affine chart. A common
bound and a.e. convergence imply convergence of the squared densities
in integral, so the correction potentials vanish uniformly.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Metric Set TopologicalSpace InteriorCMA
open scoped Topology
open PshLines.FirstPass (ComplexModel)
open KEBall KEBall.BedfordTaylor
noncomputable section
namespace PDEWeak.RoughMixed

variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem pull_ae (o : X) {P : X → Prop} (hp : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (o + (2:ℝ) • x) := by
  let e := BTScale.chart o (by norm_num : (0:ℝ) < 2)
  have hvol := BTScale.map_volume o (by norm_num : (0:ℝ) < 2) ⊤
  rw [show ((⊤ : Opens X) : Set X) = univ from rfl,Measure.restrict_univ] at hvol
  apply ae_of_ae_map (f := e) (p := P) e.measurableEmbedding.measurable.aemeasurable
  rw [hvol]
  exact Measure.ae_smul_measure (ae_restrict_of_ae hp) _

theorem correction (hn : 2 ≤ n) (o : X) {d : ℕ → X → ℝ} {B : ℝ}
    (hd : ∀ j, Measurable (d j)) (hb : ∀ j x, d j x ∈ Icc 0 B)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => d j x) atTop (𝓝 0)) :
    ∃ w : ℕ → X → ℝ, (∀ j, Continuous (w j)) ∧
      (∀ j, BTSolution (interiorBall o) (w j) (d j)) ∧
      TendstoUniformlyOn w 0 atTop (ball o 2) := by
  let _ : NeZero n := ⟨by omega⟩
  let a : ℝ := 1/2
  let p := -a • o
  let F (x : X) := o + (2:ℝ) • x
  have hF : Continuous F := by unfold F; fun_prop
  have hmap : MapsTo (fun z => p + a • z) (interiorBall o) (complexUnitBall n) := by
    intro z hz
    have he : p + a • z = a • (z-o) := by simp [p,sub_eq_neg_add]
    apply mem_ball_zero_iff.mpr
    change ‖p + a • z‖ < 1
    rw [he,norm_smul,← dist_eq_norm]
    norm_num [a]
    linarith [mem_ball.mp (show z ∈ ball o 2 from hz)]
  have hleft (z : X) : F (p + a • z) = z := by
    simp [F,p,a,smul_add,smul_smul]
  choose v hc hs hbound using fun j =>
    ball_correction hn ((hd j).comp hF.measurable) (fun _ => hb j _)
  refine ⟨fun j => zoom p a (v j),?_,?_,?_⟩
  · intro j
    have hv := hc j
    unfold zoom
    fun_prop
  · intro j
    refine ((hs j).zoom (by norm_num [a] : 0 < a) hmap).congr_ae ?_
    exact Eventually.of_forall (fun z => congrArg (d j) (hleft z))
  let e := complexCoordinates n
  let q (j : ℕ) (x : E n) := d j (F (e x))
  have hq (j : ℕ) : Measurable (q j) := (hd j).comp (hF.comp e.continuous).measurable
  have hi := square_limit (d := fun _ => 0) hq (fun j x => hb j _)
    (coords_ae (pull_ae o hl))
  have hzero : Tendsto (fun j => (4:ℝ) ^ (2*n) *
      ∫ x in unitBall n, q j x ^ 2 ∂volume0 n) atTop (𝓝 0) := by
    simpa using hi.const_mul ((4:ℝ) ^ (2*n))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hzero.eventually_lt_const (by positivity : 0 < (ε/8)^(2*n))] with j hj z hz
  have ht := (hbound j _ (hmap hz)).trans_lt hj
  have hx : |v j (p + a • z)| / 2 < ε/8 := lt_of_pow_lt_pow_left₀ _ (by positivity) ht
  rw [Pi.zero_apply,dist_zero_left,zoom,Real.norm_eq_abs,abs_mul]
  norm_num [a] at hx ⊢
  linarith

end PDEWeak.RoughMixed
