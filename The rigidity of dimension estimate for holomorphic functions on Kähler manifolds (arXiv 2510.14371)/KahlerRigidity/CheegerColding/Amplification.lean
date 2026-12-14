import KahlerRigidity.CheegerColding.SourceRank
import KahlerRigidity.CheegerColding.RegularPerturbation
import KahlerRigidity.CheegerColding.HolomorphicImageCritical
import KahlerRigidity.Euclidean
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Amplifying the source dimension using polynomial coordinates

Above the second dimension threshold, some tuple of growth functions has
a regular point. Its image then contains a neighborhood. Consequently
polynomials in the tuple are linearly independent whenever the original
polynomials are, and a degree bound on the polynomials controls growth.
-/

noncomputable section
set_option autoImplicit false

namespace KahlerRigidity.CheegerColding

open Filter Set MvPolynomial
open scoped Manifold Topology

variable {n d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] {p : X}
local notation "E" => (Fin n → ℂ)

/-- The chart estimate used to obtain full source rank also makes the
finite jet map injective in every degree. -/
private theorem finite_of_chart (ht : ThreeCircle p (holomorphicAlgebra n))
    (hc : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 p,
      dist (chartAt E p y) (chartAt E p p) ≤ M * dist p y) (l : ℕ) :
    FiniteDimensional ℂ (O n p l) := by
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source _ _
  let C : AnalyticCoordinates (Fin n) (holomorphicAlgebra n) p := by
    refine ⟨fun z => c.symm (c p + z),by simp [c.left_inv hp],fun y => c y - c p,?_,?_,?_⟩
    · filter_upwards [c.open_source.mem_nhds hp] with y hy
      rw [add_sub_cancel,c.left_inv hy]
    · simpa only [c,dist_eq_norm] using hc
    · intro f
      have h : AnalyticAt ℂ (fun z => c p + z) 0 := analyticAt_const.add analyticAt_id
      exact (Liu.analytic_chart p f.property).comp_of_eq h (add_zero _)
  let : Finite {b : Fin n →₀ ℕ // weight b ≤ l} :=
    (Finsupp.finite_of_degree_le (σ := Fin n) l).to_subtype
  let := Fintype.ofFinite {b : Fin n →₀ ℕ // weight b ≤ l}
  exact Module.Finite.of_injective (C.jet l) (C.jet_injective ht l)

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
/-- Evaluation on a tuple of growth degree at most d multiplies the
growth degree by at most d. -/
private theorem eval_growth {f : X → E} (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    {l : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P.totalDegree ≤ l) :
    (fun y => eval (f y) P) ∈ O n p (d*l) := by
  have hu (j : Fin n) : HasGrowth p d (fun y => f y j) := (hf j).2
  unfold HasGrowth at hu
  choose M hM hb using hu
  let K := ∑ j, M j
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => hM j
  obtain ⟨N,hN,hbN⟩ := growth_of_polynomial hP
  refine mem_growthSpace.mpr ⟨?_,N*(1+K)^l,by positivity,?_⟩
  · exact (mdifferentiable_iff_differentiable.mpr
      ((AnalyticOnNhd.eval_mvPolynomial P).contDiff (n := 1) |>.differentiable one_ne_zero)).comp
        (differentiable_of_coordinates hf)
  intro y
  have hy : ‖f y‖ ≤ K * (1 + dist p y)^d := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (hb j y).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hM i)
      (Finset.mem_univ j)) (by positivity)
  refine (hbN (f y)).trans ?_
  rw [dist_zero_left,pow_mul,mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hN
  rw [add_mul,one_mul]
  exact add_le_add (one_le_pow₀ (by simp)) hy

/-- A full rank tuple induces a linear injection on polynomials of any
bounded degree by evaluation. -/
theorem amplification_of_regular {f : X → E}
    (hf : ∀ j, (fun y => f y j) ∈ O n p d)
    {x : X} (hreg : (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f x).IsInvertible) (l : ℕ) :
    ∃ T : restrictTotalDegree (Fin n) ℂ l →ₗ[ℂ] O n p (d*l), Function.Injective T := by
  let T : restrictTotalDegree (Fin n) ℂ l →ₗ[ℂ] O n p (d*l) :=
    { toFun := fun P => ⟨fun y => eval (f y) P.val,
        eval_growth hf ((mem_restrictTotalDegree ..).mp P.property)⟩
      map_add' := fun P Q => Subtype.ext (funext fun y => map_add (eval (f y)) P.val Q.val)
      map_smul' := fun a P => Subtype.ext (funext fun y => smul_eval (f y) P.val a) }
  have ho : f '' univ ∈ 𝓝 (f x) :=
    HolomorphicImage.image_mem_nhds (differentiable_of_coordinates hf) hreg univ_mem
  refine ⟨T,?_⟩
  intro P Q he
  have he' : (fun z => eval z P.val) =ᶠ[𝓝 (f x)] fun z => eval z Q.val := by
    filter_upwards [ho] with z hz
    obtain ⟨y,_,rfl⟩ := hz
    exact congrFun (congrArg Subtype.val he) y
  have hall := (AnalyticOnNhd.eval_mvPolynomial P.val).eq_of_eventuallyEq
    (AnalyticOnNhd.eval_mvPolynomial Q.val) he'
  exact Subtype.ext (MvPolynomial.funext fun z => congrFun hall z)

/-- All monomials of degree at most l in n coordinates survive in the
growth space of degree d times l. -/
theorem amplification_choose (ht : ∀ y : X, ThreeCircle y (holomorphicAlgebra n))
    (hc : ∀ z : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 z,
      dist (chartAt E z y) (chartAt E z z) ≤ M * dist z y)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) (l : ℕ) :
    (n+l).choose l ≤ Module.finrank ℂ (O n p (d*l)) := by
  obtain ⟨x,f,_,hf,hreg⟩ := full_source_rank ht hc hsize isOpen_univ ⟨p,mem_univ _⟩
  obtain ⟨T,hi⟩ := amplification_of_regular hf hreg l
  let := finite_of_chart (ht p) (hc p) (d*l)
  simpa only [finrank_degree_le,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hi

/-- The amplified dimensions grow at least as fast as the nth power,
with the uniform constant 1/n!. -/
theorem growth_amplification (ht : ∀ y : X, ThreeCircle y (holomorphicAlgebra n))
    (hc : ∀ z : X, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 z,
      dist (chartAt E z y) (chartAt E z z) ≤ M * dist z y)
    (hsize : N₃ n d + 1 ≤ Module.finrank ℂ (O n p d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 1 ≤ l →
      c * (l : ℝ)^n ≤ (Module.finrank ℂ (O n p (d*l)) : ℝ) := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨1 / (n.factorial : ℝ),by positivity,fun l _ => ?_⟩
  have hb := Nat.pow_le_choose (α := ℝ) n (n+l)
  rw [Nat.choose_symm_add,show n+l+1-n = l+1 by omega] at hb
  refine le_trans ?_ (hb.trans (Nat.cast_le.mpr (amplification_choose ht hc hsize l)))
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.le_succ _)) _) hf.le

end KahlerRigidity.CheegerColding
