import KahlerRigidity.ExtremalSplitGreen
import PoincareLib.Geometry.Riemannian.ScalarOperators.Composition

/-!
# Controlling the boundary terms by a common heat integral

A scalar Li–Yau bound controls the first space derivative of the
density by a linear combination of the density and its time derivative.
The latter term will have a small primitive on each time slab. This
avoids an estimate for the Hessian of the holomorphic function at infinity.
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


variable {u v H χ ψ : X → ℝ}

theorem pairing_le (D : LeviCivitaData g) (u v : X → ℝ) (x : X) :
    |pairing D u v x| ≤ Real.sqrt (energy D u x) * Real.sqrt (energy D v x) := by
  unfold pairing
  rw [D.inner_gradient]
  exact D.abs_mvfderiv_le_gradient_norm _ _ _

/-- The scalar differential Harnack estimate controls the heat gradient.
Here c can be any fixed upper bound for the Li–Yau right hand side. -/
theorem heat_gradient (D : LeviCivitaData g) (hH : ContMDiff IR R ∞ H) {x : X}
    (hp : 0 < H x) {c : ℝ}
    (hly : energy D (Real.log ∘ H) x - 2*(D.laplacian H x/H x) ≤ c) :
    H x + Real.sqrt (energy D H x) ≤ (2+c)*H x + 2*D.laplacian H x := by
  have hid : energy D (Real.log ∘ H) x = energy D H x / H x^2 := by
    unfold energy
    rw [D.gradient_comp ((hH x).mdifferentiableAt (by simp))
      (Real.differentiableAt_log hp.ne'),Real.deriv_log]
    simp only [map_smul,smul_apply,smul_eq_mul]
    field_simp
  rw [hid] at hly
  field_simp at hly
  have hh := Real.sq_sqrt (energy_nonneg D H x)
  apply le_of_mul_le_mul_right _ hp
  nlinarith [sq_nonneg (H x - Real.sqrt (energy D H x)),energy_nonneg D H x]

def auxWeight (D : LeviCivitaData g) (u : X → ℝ) (x : X) := u x^2 + energy D u x

theorem auxWeight_nonneg (D : LeviCivitaData g) (u : X → ℝ) (x : X) :
    0 ≤ auxWeight D u x := add_nonneg (sq_nonneg _) (energy_nonneg D u x)

theorem auxWeight_continuous (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u) :
    Continuous (auxWeight D u) := (hu.continuous.pow _).add (energy_smooth D hu).continuous

/-- The four absolute values appearing in the Green identities are
bounded by the same expression before applying the cutoff. -/
theorem boundary_weights (D : LeviCivitaData g) (u : X → ℝ) {x : X}
    (hp : 0 < H x) {c : ℝ}
    (hH : H x + Real.sqrt (energy D H x) ≤ c*H x + 2*D.laplacian H x) :
    let A := auxWeight D u x * (c*H x + 2*D.laplacian H x)
    |u x * H x| * Real.sqrt (energy D u x) ≤ A ∧
    |u x ^ 2| * Real.sqrt (energy D H x) ≤ A ∧
    |pairing D u H x| * Real.sqrt (energy D u x) ≤ A ∧
    |energy D u x| * Real.sqrt (energy D H x) ≤ A := by
  intro A
  have he := energy_nonneg D u x
  have hu := Real.sq_sqrt he
  have h₁ : H x ≤ c*H x + 2*D.laplacian H x :=
    le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hH
  have h₂ : Real.sqrt (energy D H x) ≤ c*H x + 2*D.laplacian H x :=
    le_trans (le_add_of_nonneg_left hp.le) hH
  have h₃ : |u x| * Real.sqrt (energy D u x) ≤ auxWeight D u x := by
    unfold auxWeight
    nlinarith [sq_nonneg (|u x|-Real.sqrt (energy D u x)),sq_abs (u x),sq_nonneg (u x)]
  have h₄ : energy D u x * Real.sqrt (energy D H x) ≤ A :=
    mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) h₂ (Real.sqrt_nonneg _)
      (auxWeight_nonneg D u x)
  refine ⟨?_,?_,?_,by rwa [abs_of_nonneg he]⟩
  · rw [abs_mul,abs_of_pos hp,mul_right_comm]
    exact mul_le_mul h₃ h₁ hp.le (auxWeight_nonneg D u x)
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (le_add_of_nonneg_right he) h₂ (Real.sqrt_nonneg _)
      (auxWeight_nonneg D u x)
  apply le_trans (mul_le_mul_of_nonneg_right (pairing_le D u H x) (Real.sqrt_nonneg _))
  rwa [mul_right_comm,← sq,hu]

variable [MeasurableSpace X] [BorelSpace X]

theorem boundary_le (D : LeviCivitaData g) (hu : ContMDiff IR R ∞ u)
    (hχ : ContMDiff IR R ∞ χ) (hc : HasCompactSupport χ)
    (hψ : Continuous ψ) (hc' : HasCompactSupport ψ)
    {L : ℝ} (hgrad : ∀ x, Real.sqrt (energy D χ x) ≤ L*ψ x)
    (hH : ContMDiff IR R ∞ H) {F : X → ℝ} (hF : Continuous F) (hv : ContMDiff IR R ∞ v)
    {c : ℝ} (hb : ∀ x, |F x| * Real.sqrt (energy D v x) ≤
      auxWeight D u x * (c*H x + 2*D.laplacian H x)) :
    |boundary D χ F v| ≤ L*(c*avg g ψ (fun x => auxWeight D u x * H x) +
      2*avg g ψ (fun x => auxWeight D u x * D.laplacian H x)) := by
  have hW := auxWeight_continuous D hu
  have hi₁ := avg_integrable g (u:=fun x => auxWeight D u x * H x) hψ hc' (hW.mul hH.continuous)
  have hi₂ := avg_integrable g (u:=fun x => auxWeight D u x * D.laplacian H x) hψ hc' (hW.mul (D.contMDiff_laplacian hH).continuous)
  have hi := ((hi₁.const_mul c).add (hi₂.const_mul 2)).const_mul L
  have hfi := boundary_integrable D hχ hc hF hv
  unfold boundary avg
  rw [← Real.norm_eq_abs,← integral_const_mul,← integral_const_mul (2:ℝ),
    ← integral_add (hi₁.const_mul c) (hi₂.const_mul 2),← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono hfi.norm hi ?_
  intro x
  simp only [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |F x| * (Real.sqrt (energy D χ x) * Real.sqrt (energy D v x)) :=
      mul_le_mul_of_nonneg_left (pairing_le D χ v x) (abs_nonneg _)
    _ = Real.sqrt (energy D χ x) * (|F x| * Real.sqrt (energy D v x)) := by ring
    _ ≤ (L * ψ x) * (auxWeight D u x * (c*H x + 2*D.laplacian H x)) :=
      mul_le_mul (hgrad x) (hb x) (by positivity) ((Real.sqrt_nonneg _).trans (hgrad x))
    _ = _ := by ring

/-- All boundary errors in the three moment identities have a common
bound. The second auxiliary integral is the derivative of the first. -/
theorem moment_errors (D : LeviCivitaData g) (hχ : ContMDiff IR R ∞ χ)
    (hc : HasCompactSupport χ) (hψ : Continuous ψ) (hc' : HasCompactSupport ψ)
    {L : ℝ} (hgrad : ∀ x, Real.sqrt (energy D χ x) ≤ L*ψ x)
    (hu : ContMDiff IR R ∞ u) (hΔ : ∀ x, D.laplacian u x = 0)
    (hH : ContMDiff IR R ∞ H) (hp : ∀ x, 0 < H x) {c : ℝ}
    (hbound : ∀ x, H x + Real.sqrt (energy D H x) ≤ c*H x + 2*D.laplacian H x) :
    let I' := avg g χ (fun x => u x^2 * D.laplacian H x)
    let E := avg g χ (fun x => energy D u x * H x)
    let E' := avg g χ (fun x => energy D u x * D.laplacian H x)
    let P := avg g χ (fun x => u x * pairing D u H x)
    let J := avg g χ (contraction D H u)
    let T := 3*L*(c*avg g ψ (fun x => auxWeight D u x * H x) +
      2*avg g ψ (fun x => auxWeight D u x * D.laplacian H x))
    |I' - 2*E| ≤ T ∧ |E' - 2*J| ≤ T ∧ |P + E| ≤ T := by
  intro I' E E' P J T
  have wh := fun x => boundary_weights D u (hp x) (hbound x)
  have h₁ := boundary_le D hu hχ hc hψ hc' hgrad hH (c:=c) (F:=fun x => u x * H x) (hu.continuous.mul hH.continuous) hu (fun x => (wh x).1)
  have h₂ := boundary_le D hu hχ hc hψ hc' hgrad hH (c:=c) (F:=fun x => u x^2) (hu.continuous.pow _) hH (fun x => (wh x).2.1)
  have h₃ := boundary_le D hu hχ hc hψ hc' hgrad hH (c:=c) (pairing_smooth D hu hH).continuous hu (fun x => (wh x).2.2.1)
  have h₄ := boundary_le D hu hχ hc hψ hc' hgrad hH (c:=c) (energy_smooth D hu).continuous hH (fun x => (wh x).2.2.2)
  obtain ⟨hi,he,hp⟩ := moment_identities D hχ hc hu hΔ hH
  unfold I' E E' P J T
  rw [hi,he,hp]
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₂
  obtain ⟨he,hf⟩ := abs_le.mp h₃
  obtain ⟨hg,hh⟩ := abs_le.mp h₄
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [ha,hb,hc,hd,he,hf,hg,hh]

end KahlerRigidity.ExtremalSplit
