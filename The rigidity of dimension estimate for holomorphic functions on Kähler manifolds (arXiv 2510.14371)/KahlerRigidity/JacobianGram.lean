import KahlerRigidity.JacobianDifferential

/-!
# A Gram matrix and its derivatives along moving vector fields
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle
namespace KahlerRigidity.Liu.ParallelComplexStructure.Jacobian

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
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

def pairing (g : RiemannianMetric m X) (U V : ι → TM) (x : X) : Mat :=
  Matrix.of fun i j => g.inner x (U i x) (V j x)

def gram (g : RiemannianMetric m X) (U : ι → TM) (x : X) : Mat :=
  pairing g U U x

def logGram (g : RiemannianMetric m X) (U : ι → TM) (x : X) : ℝ :=
  Real.log (gram g U x).det

def connectionMatrix (D : LeviCivitaData g) (U : ι → TM)
    (x : X) (v : TX x) : Mat :=
  Matrix.of fun i j => g.inner x (D.connection (U i) x v) (U j x)

def cov (D : LeviCivitaData g) (A : TM) (U : ι → TM) : ι → TM :=
  fun i => D.covariantDerivativeOnFields A (U i)

def second (D : LeviCivitaData g) (A : TM) (U : ι → TM) (x : X) : Mat :=
  Matrix.of fun i j => g.inner x (ddField D A A (U i) x) (U j x)

variable {U V : ι → (y : X) → TangentSpace (𝓡 m) y} {A : (y : X) → TangentSpace (𝓡 m) y}

omit [Fintype ι] [DecidableEq ι] in
theorem gram_transpose (g : RiemannianMetric m X) (U : ι → TM) (x : X) :
    (gram g U x)ᵀ = gram g U x := by ext i j; exact g.symm _ _ _

omit [DecidableEq ι] in
theorem smooth_pairing (g : RiemannianMetric m X) (hu : ∀ i, SmoothField (U i) x)
    (hv : ∀ i, SmoothField (V i) x) :
    ContMDiffAt Iᵣ 𝓘(ℝ, Mat) ∞ (pairing g U V) x :=
  smooth_matrix fun i j => (inner_reg g (hu i) (hv j)).self_of_nhds

omit [DecidableEq ι] in
theorem differentiable_gram (g : RiemannianMetric m X) (hu : ∀ i, SmoothField (U i) x) :
    MDifferentiableAt Iᵣ 𝓘(ℝ,Mat) (gram g U) x :=
  (smooth_pairing g hu hu).mdifferentiableAt (by simp)

theorem smooth_logGram (g : RiemannianMetric m X) (hu : ∀ i, SmoothField (U i) x)
    (h : IsUnit (gram g U x).det) :
    SmoothGerm m (logGram g U) x := by
  have ht : ContinuousAt (fun y => (gram g U y).det) x :=
    det_smooth.continuous.continuousAt.comp (differentiable_gram g hu).continuousAt
  filter_upwards [ht.eventually_ne h.ne_zero,
    eventually_all.mpr (fun i => (hu i).eventually_nhds)] with y hy hr
  have ha : ContDiffAt ℝ ∞ (fun a : Mat => Real.log a.det) (gram g U y) :=
    det_smooth.contDiffAt.log hy
  exact ha.contMDiffAt.comp y (smooth_pairing g hr hr)

omit [DecidableEq ι] in
theorem derivative_gram (D : LeviCivitaData g) (hu : ∀ i, SmoothField (U i) x) (v : TX x) :
    mvfderiv Iᵣ (gram g U) x v =
      connectionMatrix D U x v + (connectionMatrix D U x v)ᵀ := by
  ext i j
  rw [matrix_entry (differentiable_gram g hu)]
  change mvfderiv Iᵣ (fun y => g.inner y (U i y) (U j y)) x v =
    g.inner x (D.connection (U i) x v) (U j x) + g.inner x (D.connection (U j) x v) (U i x)
  rw [inner_derivative D (hu i) (hu j),g.symm x (U i x)]

theorem derivative_logGram (D : LeviCivitaData g) (hu : ∀ i, SmoothField (U i) x)
    (h : IsUnit (gram g U x).det) (v : TX x) :
    mvfderiv Iᵣ (logGram g U) x v =
      2 * Matrix.trace (connectionMatrix D U x v * (gram g U x)⁻¹) := by
  let G := gram g U x
  let H := connectionMatrix D U x v
  have he : Matrix.trace (G⁻¹ * Hᵀ) = Matrix.trace (H * G⁻¹) := by
    rw [← Matrix.trace_transpose (G⁻¹ * Hᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv]
    rw [show Gᵀ = G from gram_transpose g U x]
  unfold logGram
  rw [det_derivative (differentiable_gram g hu) h,derivative_gram D hu v,
    Matrix.mul_add,Matrix.trace_add,he,Matrix.trace_mul_comm G⁻¹ H,two_mul]

omit [DecidableEq ι] in
theorem derivative_connectionMatrix (D : LeviCivitaData g)
    (hu : ∀ i, SmoothField (U i) x) (ha : SmoothField A x) :
    mvfderiv Iᵣ (fun y => connectionMatrix D U y (A y)) x (A x) =
      second D A U x + connectionMatrix D U x (D.connection A x (A x)) +
      gram g (cov D A U) x := by
  have hw : ∀ i, SmoothField (cov D A U i) x := fun i => connection_reg D ha (hu i)
  have hV : MDifferentiableAt Iᵣ 𝓘(ℝ,Mat) (fun y => connectionMatrix D U y (A y)) x :=
    (smooth_pairing g hw hu).mdifferentiableAt (by simp)
  ext i j
  rw [matrix_entry hV]
  change mvfderiv Iᵣ (fun y => g.inner y (cov D A U i y) (U j y)) x (A x) = _
  rw [inner_derivative D (hw i) (hu j)]
  simp only [second,Matrix.of_apply,ddField,connectionMatrix,gram,pairing,Matrix.add_apply,
    map_sub,sub_apply,sub_add_cancel]
  rfl

end KahlerRigidity.Liu.ParallelComplexStructure.Jacobian
