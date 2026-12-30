import KahlerRigidity.JacobianCurvature

/-!
# The directional Ricci formula for the Gram determinant

A frame closed under rotation, up to sign, defines a complex-linear
connection matrix in each real direction. Antilinearity in the direction
then cancels the two traces of squares.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y
local notation "IT" => ((𝓡 m).prod (𝓡 m))
local notation "TX" => TangentSpace (𝓡 m)

local notation "Iᵣ" => 𝓡 m
local notation "R" => 𝓘(ℝ, ℝ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : X}
open scoped Matrix.Norms.Operator Matrix
local notation "Mat" => Matrix ι ι ℝ

variable (K : ParallelComplexStructure D)
  {U : ι → (y : X) → TangentSpace (𝓡 m) y} {A : (y : X) → TangentSpace (𝓡 m) y}

omit [DecidableEq ι] [Fintype ι] in
theorem commutes (hu : ∀ i, SmoothField (U i) x)
    (hs : ∀ i, (∃ j, K.rotate (U i) = U j) ∨ ∃ j, K.rotate (U j) = U i)
    (b : Module.Basis ι ℝ (TX x)) (hb : ∀ i, b i = U i x)
    (T : TX x →ₗ[ℝ] TX x) (v : TX x) (ht : ∀ i, T (b i) = D.connection (U i) x v) :
    ∀ z, T (K.J x z) = K.J x (T z) := by
  have e (i j) (h : K.rotate (U i) = U j) : T (b j) = K.J x (T (b i)) := by
    rw [ht,ht,← h]
    exact K.parallel _ _ (hu i).self_of_nhds _
  have he : T ∘ₗ (K.J x).toLinearMap = (K.J x).toLinearMap ∘ₗ T := by
    apply b.ext
    intro i
    change T (K.J x (b i)) = K.J x (T (b i))
    rcases hs i with ⟨j,h⟩ | ⟨j,h⟩
    · have h' : K.J x (b i) = b j := by rw [hb,hb]; exact congrFun h x
      rw [h',e i j h]
    · have h' : K.J x (b j) = b i := by rw [hb,hb]; exact congrFun h x
      rw [e j i h,← h',K.sq,K.sq,map_neg]
  exact fun z => LinearMap.congr_fun he z

theorem plane_frame (hu : ∀ i, SmoothField (U i) x) (ha : SmoothField A x)
    (h : IsUnit (gram g U x).det) (b : Module.Basis ι ℝ (TX x))
    (hb : ∀ i, b i = U i x)
    (hj : ∀ i, ∀ᶠ y in 𝓝 x, ∀ v, K.J y (D.connection (U i) y (K.J y v)) =
      D.connection (U i) y v)
    (hs : ∀ i, (∃ j, K.rotate (U i) = U j) ∨ ∃ j, K.rotate (U j) = U i) :
    K.planeTrace (logGram g U) x (A x) = 4 * D.ricci x (A x) (A x) := by
  let T : TX x →ₗ[ℝ] TX x := b.constr ℝ fun i => D.connection (U i) x (A x)
  let S : TX x →ₗ[ℝ] TX x := -((K.J x).toLinearMap ∘ₗ T)
  have ht (i) : T (b i) = D.connection (U i) x (A x) := b.constr_basis ℝ _ _
  have hS (i) : S (b i) = D.connection (U i) x (K.rotate A x) := by
    change -(K.J x (T (b i))) = D.connection (U i) x (K.J x (A x))
    rw [ht,← (hj i).self_of_nhds (A x),K.sq,neg_neg]
  have hss : S ∘ₗ S = -(T ∘ₗ T) := by
    ext z
    change -(K.J x (T (-(K.J x (T z))))) = -(T (T z))
    rw [map_neg,commutes K hu hs b hb T (A x) ht,map_neg,neg_neg,K.sq]
  change D.hessian _ x (A x) (A x) +
    D.hessian _ x (K.rotate A x) (K.rotate A x) = _
  rw [hessian_logGram D hu ha h b hb T ht,
    hessian_logGram D hu (K.rotate_reg ha) h b hb S hS, hss, map_neg]
  linarith only [second_trace K hu ha h b hb hj]

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
