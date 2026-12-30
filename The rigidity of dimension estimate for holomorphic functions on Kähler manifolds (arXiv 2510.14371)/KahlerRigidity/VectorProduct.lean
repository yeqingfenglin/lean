import KahlerRigidity.VectorPairs

/-!
# Localization of the antiholomorphic energy of a tangent field

The two derivatives of the cutoff along a vector and its rotation each
contribute the full squared norm of the gradient after taking the trace.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter PoincareMT Metric MeasureTheory
open scoped Topology Manifold ContDiff Bundle InnerProductSpace

namespace KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight

variable {m : ℕ} {X : Type*} [MetricSpace X]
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


variable {f : X → ℝ}

theorem sum_metric_squares (g : RiemannianMetric m X) (x : X) (a : TX x) :
    ∑ i, g.inner x a (g.orthonormalBasis x i) ^ 2 = g.inner x a a := by
  have h := congrArg (g.inner x a) (resolve_metric g x a)
  simpa only [map_sum,map_smul,smul_eq_mul,pow_two] using h

theorem sum_derivative (f : X → ℝ) (x : X) :
    ∑ i, ((mvfderiv Iᵣ f x (g.orthonormalBasis x i))^2 +
      (mvfderiv Iᵣ f x (K.J x (g.orthonormalBasis x i)))^2) =
      2 * g.inner x (D.gradient f x) (D.gradient f x) := by
  rw [Finset.sum_add_distrib]
  simp_rw [← D.inner_gradient]
  have hr : ∀ v, g.inner x (D.gradient f x) (K.J x v) =
      -g.inner x (K.J x (D.gradient f x)) v := fun v => by rw [K.skew,neg_neg]
  simp_rw [hr,neg_sq]
  rw [sum_metric_squares,sum_metric_squares,K.isometry,two_mul]

def crossTerm (f : X → ℝ) (V : TM) (x : X) (a : TX x) : TX x :=
  mvfderiv Iᵣ f x a • V x + mvfderiv Iᵣ f x (K.J x a) • K.J x (V x)

theorem crossTerm_sq (f : X → ℝ) (V : TM) (x : X) (a : TX x) :
    g.inner x (crossTerm K f V x a) (crossTerm K f V x a) =
      ((mvfderiv Iᵣ f x a)^2 + (mvfderiv Iᵣ f x (K.J x a))^2) * g.inner x (V x) (V x) := by
  have hJ : g.inner x (V x) (K.J x (V x)) = 0 := by
    linarith [K.skew x (V x) (V x),g.symm x (V x) (K.J x (V x))]
  simp only [crossTerm,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,K.isometry,
    g.symm x (K.J x (V x)) (V x),hJ]
  ring

theorem sum_crossTerm (f : X → ℝ) (V : TM) (x : X) :
    (∑ i, g.inner x (crossTerm K f V x (g.orthonormalBasis x i))
      (crossTerm K f V x (g.orthonormalBasis x i))) =
      2 * g.inner x (D.gradient f x) (D.gradient f x) * g.inner x (V x) (V x) := by
  simp_rw [crossTerm_sq,← Finset.sum_mul,sum_derivative]

theorem dbar_product (hf : ContMDiff Iᵣ R ∞ f) (hV : ContMDiff Iᵣ IT ∞ (T% V))
    (x : X) (a : TX x) :
    dbar K (f • V) x a = f x • dbar K V x a + crossTerm K f V x a := by
  rw [dbar_smul K hf hV,add_assoc]
  rfl

theorem energy_localize (hf : ContMDiff Iᵣ R ∞ f) (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    energy K (f • V) (f • V) x = energy K V (f • f • V) x +
      2 * g.inner x (D.gradient f x) (D.gradient f x) * g.inner x (V x) (V x) := by
  have hs : ContMDiff Iᵣ IT ∞ (T% (f • V)) := fun y => (hf y).smul_section (hV y)
  rw [← sum_crossTerm K f V x,energy,energy,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := g.orthonormalBasis x i
  have h : crossTerm K f (f • V) x a = f x • crossTerm K f V x a := by
    unfold crossTerm
    rw [show (f • V) x = f x • V x by rfl,map_smul,smul_add,
      smul_comm (mvfderiv Iᵣ f x a) (f x),smul_comm (mvfderiv Iᵣ f x (K.J x a)) (f x)]
  rw [dbar_product K hf hs,dbar_product K hf hV,h]
  simp only [a,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
    g.symm x (crossTerm K f V x (g.orthonormalBasis x i))
      (dbar K V x (g.orthonormalBasis x i))]
  ring

theorem energy_product_le (hf : ContMDiff Iᵣ R ∞ f)
    (hV : ContMDiff Iᵣ IT ∞ (T% V)) (x : X) :
    energy K (f • V) (f • V) x ≤ 2 * f x^2 * energy K V V x +
      4 * g.inner x (D.gradient f x) (D.gradient f x) * g.inner x (V x) (V x) := by
  have hh : 4 * g.inner x (D.gradient f x) (D.gradient f x) * g.inner x (V x) (V x) =
      2 * (2 * g.inner x (D.gradient f x) (D.gradient f x) * g.inner x (V x) (V x)) := by ring
  rw [hh,← sum_crossTerm K f V x,energy,energy,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let a := g.orthonormalBasis x i
  have h := UniformWeight.inner_nonneg g x
    (f x • dbar K V x a - crossTerm K f V x a)
  rw [dbar_product K hf hV]
  simp only [map_add,add_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul] at h ⊢
  linarith only [h]

end KahlerRigidity.Liu.ParallelComplexStructure.VectorWeight
