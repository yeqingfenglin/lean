import KahlerRigidity.ExtremalSplitErrors
import KahlerRigidity.ExtremalSplitGrowth
import KahlerRigidity.ExtremalSplitDefect
import PoincareLib.Geometry.Riemannian.Heat.Energy.Cutoff

/-!
# Smooth cutoffs and primitives of the localization errors

Spatial localization is chosen after the time slab. For a fixed
harmonic function the primitive controlling all three boundary terms
is uniformly bounded by a constant times the cutoff gradient bound.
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


theorem small_cutoffs [ConnectedSpace X] (D : LeviCivitaData g) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (x : X) (r : ℝ)
    {L : ℝ} (hL : 0 < L) :
    ∃ χ ψ : X → ℝ, ContMDiff IR R ∞ χ ∧ HasCompactSupport χ ∧
      Continuous ψ ∧ HasCompactSupport ψ ∧
      (∀ y, χ y ∈ Icc 0 1) ∧ (∀ y, ψ y ∈ Icc 0 1) ∧
      (∀ y ∈ Metric.ball x r, χ y = 1) ∧
      ∀ y, Real.sqrt (energy D χ y) ≤ L*ψ y := by
  let ρ := max 1 (max r (heatCutoffConstant/L))
  have hρ : 1 ≤ ρ := le_max_left _ _
  have hρ' := zero_lt_one.trans_le hρ
  obtain ⟨χ,hχ,hχc,hχb,hχ1,hχs,hg⟩ := D.exists_intrinsic_ball_cutoff hc x hρ
  obtain ⟨ψ,hψ,hψc,hψb,hψ1,_⟩ := D.exists_intrinsic_ball_cutoff hc x
    (show 1 ≤ 5*ρ by linarith)
  refine ⟨χ,ψ,hχ,hχc,hψ.continuous,hψc,hχb,hψb,?_,?_⟩
  · intro y hy
    apply hχ1
    rw [← hd,dist_comm]
    exact (Metric.mem_ball.mp hy).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  intro y
  by_cases hy : y ∈ tsupport χ
  · rw [hψ1 y (hχs hy),mul_one]
    have hL' : heatCutoffConstant/L ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
    refine (Real.sqrt_le_sqrt (hg y)).trans ?_
    rw [Real.sqrt_sq (div_nonneg heatCutoffConstant_pos.le hρ'.le)]
    rwa [div_le_iff₀ hρ',mul_comm,← div_le_iff₀ hL]
  rw [energy,D.gradient_eq_zero_of_notMem_tsupport hy]
  simpa using mul_nonneg hL.le (hψb y).1

variable [MeasurableSpace X] [BorelSpace X]
  {H : ℝ × X → ℝ} {p : X} {d : ℕ}

def HeatTests (D : LeviCivitaData g) (H : ℝ × X → ℝ) : Prop :=
  ∀ χ : X → ℝ, Continuous χ → HasCompactSupport χ →
    ∀ F : X → ℝ, Continuous F → ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => avg g χ (fun x => F x * H (s,x)))
        (avg g χ (fun x => F x * D.laplacian (fun y => H (t,y)) x)) t

def CutoffBounds (D : LeviCivitaData g) (H : ℝ × X → ℝ) (u : X → ℝ)
    (d : ℕ) (M : ℝ) : Prop :=
  ∀ t, 0 < t → ∀ χ : X → ℝ, Continuous χ → (∀ x, χ x ∈ Icc 0 1) →
    |∫ x, χ x * (u x)^2 * H (t,x) ∂g.volumeMeasure| ≤ M*t^d ∧
    |∫ x, χ x * auxWeight D u x * H (t,x) ∂g.volumeMeasure| ≤ M*(1+t^d)

def ScalarControl (D : LeviCivitaData g) (H : ℝ × X → ℝ) (a b c : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ x, H (t,x) + Real.sqrt (energy D (fun y => H (t,y)) x) ≤
    c*H (t,x) + 2*D.laplacian (fun y => H (t,y)) x

def errorScale (b c M : ℝ) (d : ℕ) := 3*(c*M*(1+b^d)*b+2*M*(1+b^d))

theorem scalar_slab (hH : HeatDensity D p H) (hT : HeatTests D H)
    {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (hcontrol : ScalarControl D H a b c)
    {u : X → ℝ} (hu : ContMDiff IR R ∞ u) (hΔ : ∀ x, D.laplacian u x = 0)
    {M : ℝ} (hM : 0 < M) (hb : CutoffBounds D H u d M)
    {χ ψ : X → ℝ} (hχ : ContMDiff IR R ∞ χ) (hχc : HasCompactSupport χ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hχb : ∀ x, χ x ∈ Icc 0 1) (hψb : ∀ x, ψ x ∈ Icc 0 1)
    {L : ℝ} (hL : 0 < L) (hgrad : ∀ x, Real.sqrt (energy D χ x) ≤ L*ψ x) :
    ∃ I E P J T : ℝ → ℝ, ∀ t ∈ Icc a b,
      |I t| ≤ M*t^d ∧ |T t| ≤ L*errorScale b c M d ∧
      defect d t (I t) (E t) (P t) (J t) =
        avg g χ (pointDefect D (fun y => H (t,y)) u d t) ∧
      ∃ di de dt : ℝ, HasDerivAt I di t ∧ HasDerivAt E de t ∧ HasDerivAt T dt t ∧
        |di - 2*E t| ≤ dt ∧ |de - 2*J t| ≤ dt ∧ |P t + E t| ≤ dt := by
  let I := fun t => avg g χ (fun x => u x^2 * H (t,x))
  let E := fun t => avg g χ (fun x => energy D u x * H (t,x))
  let P := fun t => avg g χ (fun x => u x * pairing D u (fun y => H (t,y)) x)
  let J := fun t => avg g χ (contraction D (fun y => H (t,y)) u)
  let U := fun t => avg g ψ (fun x => auxWeight D u x * H (t,x))
  let W := c*M*(1+b^d)
  let T := fun t => 3*L*(W*t + 2*U t)
  refine ⟨I,E,P,J,T,?_⟩
  intro t ht
  have ht₀ := ha.trans_le ht.1
  have hb₀ := ht₀.trans_le ht.2
  have hW : 0 < W := by unfold W; positivity
  have hI : |I t| ≤ M*t^d := by
    unfold I avg
    simp_rw [← mul_assoc]
    exact (hb t ht₀ χ hχ.continuous hχb).1
  have hU : |U t| ≤ M*(1+b^d) := by
    unfold U avg
    simp_rw [← mul_assoc]
    exact (hb t ht₀ ψ hψ hψb).2.trans (by gcongr; exact ht.2)
  have hT' : |T t| ≤ L*errorScale b c M d := by
    unfold T errorScale
    rw [abs_mul,abs_of_pos (by positivity : 0 < 3*L)]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 3*L)).trans
    rw [abs_of_pos (mul_pos hW ht₀),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hx := add_le_add (mul_le_mul_of_nonneg_left ht.2 hW.le)
      (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 2))
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 3*L)).trans_eq
    unfold W
    ring
  have hId := hT χ hχ.continuous hχc (fun x => (u x)^2) (hu.continuous.pow _) t ht₀
  have hEd := hT χ hχ.continuous hχc _ (energy_smooth D hu).continuous t ht₀
  have hUd := hT ψ hψ hψc _ (auxWeight_continuous D hu) t ht₀
  let du := avg g ψ (fun x => auxWeight D u x * D.laplacian (fun y => H (t,y)) x)
  have hTd : HasDerivAt T (3*L*(W + 2*du)) t := by
    have hw : HasDerivAt (fun s => W*s) W t := by simpa using! (hasDerivAt_id t).const_mul W
    exact (hw.add (hUd.const_mul 2)).const_mul (3*L)
  refine ⟨hI,hT',(avg_defect D hχ.continuous hχc (hH.slice ht₀) hu d t).symm,
    _,_,_,hId,hEd,hTd,?_⟩
  have hle : 3*L*(c*U t + 2*du) ≤ 3*L*(W + 2*du) := by
    unfold W
    rw [mul_assoc c]
    gcongr
    exact (le_abs_self _).trans hU
  obtain ⟨h₁,h₂,h₃⟩ := moment_errors D hχ hχc hψ hψc hgrad hu hΔ
    (hH.slice ht₀) (hH.positive t ht₀) (hcontrol t ht)
  exact ⟨h₁.trans hle,h₂.trans hle,h₃.trans hle⟩

end KahlerRigidity.ExtremalSplit
