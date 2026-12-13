import CriticalMT.WeightedComparison
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Continuous plurisubharmonic functions determine finite measures

Differences of continuous PSH functions form a sublattice. Translated
quadratics interpolate arbitrary values at two points. The lattice
Stone–Weierstrass theorem then gives density on any compact set.
-/

set_option autoImplicit false
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction
open KEBall KEBall.BedfordTaylor KEBall.Cegrell PshLines
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (IsLocallyBoundedPshOn)
noncomputable section
namespace CriticalMT.FiniteMass
variable {n : ℕ} {Ω : Opens (ComplexModel n)} {K : Set (ComplexModel n)}

structure Test (Ω : Opens (ComplexModel n)) (u : ComplexModel n → ℝ) : Prop where
  cont : Continuous u
  psh : IsLocallyBoundedPshOn Ω u

namespace Test
variable {f g : ComplexModel n → ℝ}

theorem const (Ω : Opens (ComplexModel n)) (c : ℝ) : Test Ω (fun _ => c) :=
  ⟨continuous_const,locallyBoundedPsh_const c⟩

theorem add (hf : Test Ω f) (hg : Test Ω g) : Test Ω (fun z => f z + g z) :=
  ⟨hf.cont.add hg.cont,locallyBoundedPsh_add hf.psh hg.psh⟩

theorem mul (hf : Test Ω f) {c : ℝ} (hc : 0 < c) : Test Ω (fun z => c * f z) :=
  ⟨continuous_const.mul hf.cont,locallyBoundedPsh_const_mul hf.psh hc⟩

theorem max (hf : Test Ω f) (hg : Test Ω g) : Test Ω (fun z => max (f z) (g z)) :=
  ⟨hf.cont.max hg.cont,locallyBoundedPsh_max hf.psh hg.psh⟩

theorem quadratic (Ω : Opens (ComplexModel n)) (a : ComplexModel n) :
    Test Ω (fun z => ‖-a+z‖^2) := by
  have hc : Continuous (fun z => ‖-a+z‖^2) := by fun_prop
  refine ⟨hc,?_,?_⟩
  · intro x _
    exact PlurisubharmonicAt.comp_affine (ContinuousLinearMap.id ℂ _) (-a)
      (plurisubharmonicAt_norm_sq (-a+x))
  · intro x hx
    let C := |‖-a+x‖^2|+1
    let U : Opens (ComplexModel n) :=
      ⟨{z | |‖-a+z‖^2| < C}, isOpen_lt hc.abs continuous_const⟩
    exact ⟨Ω ⊓ U, ⟨hx, lt_add_one |‖-a+x‖^2|⟩,inf_le_left,C,fun z hz =>
      (show |‖-a+z‖^2| < C from hz.2).le⟩

end Test

def differences (Ω : Opens (ComplexModel n)) (K : Set (ComplexModel n)) : Set C(K,ℝ) :=
  {φ | ∃ f g : ComplexModel n → ℝ, Test Ω f ∧ Test Ω g ∧ ∀ x : K, φ x = f x - g x}

theorem dense_tests (Ω : Opens (ComplexModel n)) [CompactSpace K] :
    closure (differences Ω K) = ⊤ := by
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨0,_,_,Test.const Ω 0,Test.const Ω 0,by intro; simp⟩
  · rintro φ ⟨f,g,hf,hg,hφ⟩ ψ ⟨a,b,ha,hb,hψ⟩
    refine ⟨_,_,hf.add ha, (hg.add ha).max (hb.add hf),fun x => ?_⟩
    change min (φ x) (ψ x) = _
    rw [hφ,hψ]
    grind
  · rintro φ ⟨f,g,hf,hg,hφ⟩ ψ ⟨a,b,ha,hb,hψ⟩
    refine ⟨_,_,(hf.add hb).max (ha.add hg),hg.add hb,fun x => ?_⟩
    change max (φ x) (ψ x) = _
    rw [hφ,hψ]
    grind
  · intro v x y
    by_cases he : v x = v y
    · exact ⟨ContinuousMap.const _ (v x),
        ⟨_,_,Test.const Ω (v x),Test.const Ω 0,by intro; simp⟩,rfl,he⟩
    have hxy : -(x : ComplexModel n) + (y : ComplexModel n) ≠ 0 :=
      fun h => he (congrArg v (Subtype.ext (neg_add_eq_zero.mp h)))
    let c := (v y - v x) / ‖-(x : ComplexModel n) + (y : ComplexModel n)‖^2
    have hden : 0 < ‖-(x : ComplexModel n) + (y : ComplexModel n)‖^2 :=
      pow_pos (norm_pos_iff.mpr hxy) _
    have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm he)) hden.ne'
    let φ : C(K,ℝ) := ⟨fun z => v x + c * ‖-(x : ComplexModel n) + (z : ComplexModel n)‖^2,
      by fun_prop⟩
    refine ⟨φ,?_,by simp [φ],?_⟩
    · rcases lt_or_gt_of_ne hc with h | h
      · refine ⟨_,_,Test.const Ω (v x),(Test.quadratic Ω x).mul (neg_pos.mpr h),fun z => ?_⟩
        simp [φ, sub_eq_add_neg]
      exact ⟨_,_,(Test.const Ω (v x)).add ((Test.quadratic Ω x).mul h),Test.const Ω 0,
        fun z => by simp [φ]⟩
    · simp [φ,c, div_mul_cancel₀ _ hden.ne']

private theorem continuous_int [CompactSpace K] (μ : FiniteMeasure K) :
    Continuous (fun f : C(K,ℝ) => ∫ x, f x ∂(μ : Measure K)) := by
  apply LipschitzWith.continuous (K := μ.mass)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), mul_comm]
  have h := norm_integral_le_of_norm_le_const (μ := (μ : Measure K)) (f := fun x => f x - g x)
    (Eventually.of_forall fun x => (f-g).norm_coe_le_norm x)
  exact h

theorem ext_tests [CompactSpace K] {μ ν : FiniteMeasure K}
    (h : ∀ f : ComplexModel n → ℝ, Test Ω f →
      (∫ x : K, f x ∂(μ : Measure K)) = ∫ x : K, f x ∂(ν : Measure K)) :
    μ = ν := by
  have hs := isClosed_eq (continuous_int μ) (continuous_int ν)
  have hsub : differences Ω K ⊆
      {f : C(K,ℝ) | (∫ x, f x ∂(μ : Measure K)) = ∫ x, f x ∂(ν : Measure K)} := by
    rintro φ ⟨f,g,hf,hg,he⟩
    change (∫ x, φ x ∂(μ : Measure K)) = ∫ x, φ x ∂(ν : Measure K)
    have hi (ρ : FiniteMeasure K) (w : ComplexModel n → ℝ) (hw : Test Ω w) :
        Integrable (fun x : K => w x) (ρ : Measure K) :=
      (hw.cont.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [he]
    rw [integral_sub (hi μ _ hf) (hi μ _ hg), integral_sub (hi ν _ hf) (hi ν _ hg), h f hf, h g hg]
  have hd := closure_minimal hsub hs
  rw [dense_tests Ω] at hd
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  exact hd (show f.toContinuousMap ∈ (⊤ : Set C(K,ℝ)) from trivial)

end CriticalMT.FiniteMass
