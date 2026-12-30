import Applications.SectionalQuestions

/-!
Check the real-tangent curvature convention against Definitions 1.1 and 6.1.
A vector in the complexified real tangent space is represented by its real and
imaginary parts. The eigenspace equation for the complex-linear extension of J
is J a = i a. The four-tensor of PoincareMT has the slot order g(R(u,v)z,w).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open PoincareMT KahlerRigidity KahlerRigidity.Liu
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.PaperSupplement.ComplexCurvature

/-- Complex extension of a bilinear function in two real arguments. -/
def extendTwo {V : Type*} (F : V → V → ℂ) (a b : V × V) : ℂ :=
  F a.1 b.1 - F a.2 b.2 + Complex.I * (F a.1 b.2 + F a.2 b.1)

def conjugate {V : Type*} [Neg V] (v : V × V) : V × V := (v.1,-v.2)

private theorem alternating_pair {V : Type*} [AddCommGroup V]
    (F : V → V → ℂ) (hn : ∀ u v, F (-u) v = -F u v)
    (hz : ∀ u, F u u = 0) (hs : ∀ u v, F u v = -F v u) (u v : V) :
    extendTwo F (u,-v) (u,v) = 2 * Complex.I * F u v := by
  simp only [extendTwo,hn,hz,hs v u]
  ring

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (K : ParallelComplexStructure D) (x : X)

local notation "V" => TangentSpace (𝓡 m) x

def isOneZero (a : V × V) : Prop :=
  (K.J x a.1, K.J x a.2) = (-a.2, a.1)

def lift (u : V) : V × V := (u,-K.J x u)

theorem eigenspace_iff (a : V × V) : isOneZero K x a ↔ ∃ u, a = lift K x u := by
  constructor
  · intro h
    refine ⟨a.1,Prod.ext rfl ?_⟩
    have h₁ : K.J x a.1 = -a.2 := congrArg Prod.fst h
    simp [lift,h₁]
  rintro ⟨u,rfl⟩
  simp [isOneZero,lift,K.sq]

def pairing (g : RiemannianMetric m X) (x : X)
    (a b : TangentSpace (𝓡 m) x × TangentSpace (𝓡 m) x) : ℂ :=
  extendTwo (fun u v => (g.inner x u v : ℂ)) a (conjugate b)

/-- R(A, B, C, E) = g_C(R(A,B) C, E). -/
def curvature (D : LeviCivitaData g) (x : X)
    (a b c e : TangentSpace (𝓡 m) x × TangentSpace (𝓡 m) x) : ℂ :=
  extendTwo (fun w z => extendTwo
    (fun u v => (D.curvatureTensor x u v z w : ℂ)) a b) c e

theorem pairing_lift (u v : V) :
    pairing g x (lift K x u) (lift K x v) = 2 * K.hermitianPair x u v := by
  apply Complex.ext <;>
    simp [pairing,extendTwo,conjugate,lift,ParallelComplexStructure.hermitianPair,
      K.skew,K.sq] <;> ring

private theorem first_pair (u v z w : V) :
    extendTwo (fun a b => (D.curvatureTensor x a b z w : ℂ)) (u,-v) (u,v) =
      2 * Complex.I * (D.curvatureTensor x u v z w : ℂ) := by
  apply alternating_pair
  · intro a b
    have h : D.curvatureTensor x (-a) b z w = -D.curvatureTensor x a b z w := by
      simpa using D.curvatureTensor_smul_first x (-1) a b z w
    simp [h]
  · intro a
    simp [D.curvatureTensor_zero_first]
  · intro a b
    rw [D.curvatureTensor_swap_first x a b,Complex.ofReal_neg]

theorem curvature_lift (u v : V) :
    curvature D x (lift K x u) (conjugate (lift K x u))
      (lift K x v) (conjugate (lift K x v)) =
      4 * (D.curvatureTensor x u (K.J x u) v (K.J x v) : ℂ) := by
  have hpair : ∀ w z : V, extendTwo (fun a b => (D.curvatureTensor x a b z w : ℂ))
      (lift K x u) (conjugate (lift K x u)) =
        2 * Complex.I * (D.curvatureTensor x u (K.J x u) z w : ℂ) := by
    intro w z
    simpa only [lift,conjugate,neg_neg] using first_pair (D:=D) x u (K.J x u) z w
  unfold curvature
  simp_rw [hpair]
  simp only [lift,conjugate,neg_neg]
  rw [alternating_pair]
  · rw [D.curvatureTensor_swap_last x u (K.J x u) (K.J x v) v,Complex.ofReal_neg]
    linear_combination -4 * (D.curvatureTensor x u (K.J x u) v (K.J x v) : ℂ) *
      Complex.I_sq
  · intro a b
    have h : D.curvatureTensor x u (K.J x u) b (-a) =
        -D.curvatureTensor x u (K.J x u) b a := by
      simpa using D.curvatureTensor_smul_last x (-1) u (K.J x u) b a
    simp [h]
  · intro a
    simp [D.curvatureTensor_zero_last]
  · intro a b
    rw [D.curvatureTensor_swap_last x u (K.J x u) b a,Complex.ofReal_neg,mul_neg]

theorem norm_lift (u : V) :
    (pairing g x (lift K x u) (lift K x u)).re = 2 * g.inner x u u := by
  rw [pairing_lift,K.hermitianPair_self]
  simp

theorem cross_lift (u v : V) :
    Complex.normSq (pairing g x (lift K x u) (lift K x v)) =
      4 * Complex.normSq (K.hermitianPair x u v) := by
  rw [pairing_lift,map_mul]
  norm_num

theorem bisectional_iff (c : ℝ) :
    K.BisectionalLowerBound c ↔
      ∀ y : X, ∀ a b, isOneZero K y a → isOneZero K y b →
        c * ((pairing g y a a).re * (pairing g y b b).re +
            Complex.normSq (pairing g y a b)) ≤
          (curvature D y a (conjugate a) b (conjugate b)).re := by
  constructor
  · intro h y a b ha hb
    obtain ⟨u,rfl⟩ := (eigenspace_iff K y a).mp ha
    obtain ⟨v,rfl⟩ := (eigenspace_iff K y b).mp hb
    rw [norm_lift,norm_lift,cross_lift,curvature_lift]
    norm_num
    linarith only [h y u v]
  intro h y u v
  have hc := h y (lift K y u) (lift K y v)
    ((eigenspace_iff K y _).mpr ⟨u,rfl⟩) ((eigenspace_iff K y _).mpr ⟨v,rfl⟩)
  rw [norm_lift,norm_lift,cross_lift,curvature_lift] at hc
  norm_num at hc
  linarith only [hc]

theorem sectional_iff (c : ℝ) :
    K.SectionalLowerBound c ↔
      ∀ y : X, ∀ a, isOneZero K y a →
        c * (pairing g y a a).re^2 ≤
          (curvature D y a (conjugate a) a (conjugate a)).re := by
  constructor
  · intro h y a ha
    obtain ⟨u,rfl⟩ := (eigenspace_iff K y a).mp ha
    rw [norm_lift,curvature_lift]
    norm_num
    linarith only [h y u]
  intro h y u
  have hc := h y (lift K y u) ((eigenspace_iff K y _).mpr ⟨u,rfl⟩)
  rw [norm_lift,curvature_lift] at hc
  norm_num at hc
  linarith only [hc]

end KahlerRigidity.PaperSupplement.ComplexCurvature
