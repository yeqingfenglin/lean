import KahlerRigidity.ExtremalSplitGreen
import KahlerRigidity.ExtremalSplitFrequency
import KahlerRigidity.LiuLog
import KahlerRigidity.RadialContact

/-!
# Pointwise heat frequency defect and the equality conditions

The defect for a complex-valued function is the sum of the two
defects for its real components. The Cauchy–Riemann equations turn
the Hessian terms into the trace on a single complex plane. What
remains is a sum of squares measuring the Euler equations.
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

open Liu

variable {u v H : X → ℝ}

def pointDefect (D : LeviCivitaData g) (H u : X → ℝ) (d t : ℝ) (x : X) :=
  contraction D H u x + (1/(2*t)) * (energy D u x * H x) +
    (d/t) * (u x * pairing D u H x) + (d/(2*t))^2 * (u x^2 * H x)

def eulerError (D : LeviCivitaData g) (H u : X → ℝ) (d t : ℝ) (x : X) :=
  pairing D u H x + d/(2*t)*u x*H x

def harnackForm (K : ParallelComplexStructure D)
    (H : X → ℝ) (t : ℝ) (x : X) (w : TX x) :=
  K.planeTrace (Real.log ∘ H) x w + g.inner x w w / t

def MatrixHarnack (K : ParallelComplexStructure D) (H : ℝ × X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x w, 0 ≤ harnackForm K (fun y => H (t,y)) t x w

theorem pointDefect_continuous (D : LeviCivitaData g)
    (hH : ContMDiff IR R ∞ H) (hu : ContMDiff IR R ∞ u) (d t : ℝ) :
    Continuous (pointDefect D H u d t) :=
  (((contraction_smooth D hH hu).continuous.add (continuous_const.mul
    ((energy_smooth D hu).continuous.mul hH.continuous))).add (continuous_const.mul
    (hu.continuous.mul (pairing_smooth D hu hH).continuous))).add (continuous_const.mul
      ((hu.continuous.pow _).mul hH.continuous))

theorem pointDefect_formula (D : LeviCivitaData g) (hH : ContMDiff IR R ∞ H)
    (hu : ContMDiff IR R ∞ u) (d t : ℝ) {x : X} (hx : 0 < H x) :
    H x * pointDefect D H u d t x =
      H x^2 * (D.hessian (Real.log ∘ H) x (D.gradient u x) (D.gradient u x)
        + energy D u x / (2*t)) + eulerError D H u d t x ^ 2 := by
  have hh := Liu.hessian_log D isOpen_univ (mem_univ x) hH.contMDiffOn hx (D.gradient u x)
  have hp : pairing D u H x = mvfderiv IR H x (D.gradient u x) :=
    (pairing_symm D u H x).trans (D.inner_gradient H x _)
  unfold pointDefect eulerError
  rw [contraction_eq D hH hu,hp,mul_add (H x ^ 2),hh]
  ring

theorem complex_defect_formula (K : ParallelComplexStructure D) (hH : ContMDiff IR R ∞ H)
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) (hcr : K.IsCR u v)
    (d t : ℝ) {x : X} (hx : 0 < H x) :
    H x * (pointDefect D H u d t x + pointDefect D H v d t x) =
      H x^2 * harnackForm K H t x (D.gradient u x) +
        eulerError D H u d t x ^ 2 + eulerError D H v d t x ^ 2 := by
  rw [mul_add,pointDefect_formula D hH hu _ _ hx,pointDefect_formula D hH hv _ _ hx]
  unfold harnackForm ParallelComplexStructure.planeTrace energy
  rw [K.gradient_im hcr,K.isometry]
  ring

theorem complex_defect_nonneg (K : ParallelComplexStructure D) (hH : ContMDiff IR R ∞ H)
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) (hcr : K.IsCR u v)
    (d t : ℝ) {x : X} (hx : 0 < H x) (hm : 0 ≤ harnackForm K H t x (D.gradient u x)) :
    0 ≤ pointDefect D H u d t x + pointDefect D H v d t x := by
  apply nonneg_of_mul_nonneg_right _ hx
  rw [complex_defect_formula K hH hu hv hcr _ _ hx]
  positivity

theorem complex_defect_zero (K : ParallelComplexStructure D) (hH : ContMDiff IR R ∞ H)
    (hu : ContMDiff IR R ∞ u) (hv : ContMDiff IR R ∞ v) (hcr : K.IsCR u v)
    {d t : ℝ} {x : X} (hx : 0 < H x) (hm : 0 ≤ harnackForm K H t x (D.gradient u x))
    (hz : pointDefect D H u d t x + pointDefect D H v d t x = 0) :
    harnackForm K H t x (D.gradient u x) = 0 ∧
      eulerError D H u d t x = 0 ∧ eulerError D H v d t x = 0 := by
  have h := complex_defect_formula K hH hu hv hcr d t hx
  rw [hz,mul_zero] at h
  have hn := mul_nonneg (sq_nonneg (H x)) hm
  refine ⟨(mul_eq_zero.mp (show H x^2 * harnackForm K H t x (D.gradient u x) = 0
      from by linarith [sq_nonneg (eulerError D H u d t x),
        sq_nonneg (eulerError D H v d t x)])).resolve_left (by positivity),
    sq_eq_zero_iff.mp ?_,sq_eq_zero_iff.mp ?_⟩ <;>
    linarith [sq_nonneg (eulerError D H u d t x),sq_nonneg (eulerError D H v d t x)]

variable [MeasurableSpace X] [BorelSpace X]

theorem avg_defect (D : LeviCivitaData g) {χ : X → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hH : ContMDiff IR R ∞ H) (hu : ContMDiff IR R ∞ u)
    (d t : ℝ) :
    avg g χ (pointDefect D H u d t) =
      defect d t (avg g χ (fun x => u x ^ 2 * H x))
        (avg g χ (fun x => energy D u x * H x))
        (avg g χ (fun x => u x * pairing D u H x))
        (avg g χ (contraction D H u)) := by
  let F := contraction D H u
  let G := fun x => energy D u x * H x
  let P := fun x => u x * pairing D u H x
  let I := fun x => u x ^ 2 * H x
  have hF : Continuous F := (contraction_smooth D hH hu).continuous
  have hG : Continuous G := (energy_smooth D hu).continuous.mul hH.continuous
  have hP : Continuous P := hu.continuous.mul (pairing_smooth D hu hH).continuous
  have hI : Continuous I := (hu.continuous.pow _).mul hH.continuous
  let A := fun x => F x + (1/(2*t))*G x
  let B := fun x => A x + (d/t)*P x
  have hA : Continuous A := hF.add (continuous_const.mul hG)
  have hB : Continuous B := hA.add (continuous_const.mul hP)
  change avg g χ (fun x => B x + (d/(2*t))^2 * I x) =
    defect d t (avg g χ I) (avg g χ G) (avg g χ P) (avg g χ F)
  rw [avg_add g (v:=fun x => (d/(2*t))^2 * I x) hχ hc hB
    (continuous_const.mul hI),avg_smul]
  unfold B
  rw [avg_add g (v:=fun x => (d/t)*P x) hχ hc hA (continuous_const.mul hP),avg_smul]
  unfold A
  rw [avg_add g (v:=fun x => (1/(2*t))*G x) hχ hc hF (continuous_const.mul hG),avg_smul]
  unfold defect
  ring

theorem defect_add (d t I E P J I' E' P' J' : ℝ) :
    defect d t (I+I') (E+E') (P+P') (J+J') =
      defect d t I E P J + defect d t I' E' P' J' := by
  unfold defect
  ring

end KahlerRigidity.ExtremalSplit
