import KahlerRigidity
import PoincareLib.Geometry.Riemannian.Compactness.IntrinsicMetric

/-!
The geometric model can be supplied from a Hermitian metric whose fundamental
two-form is closed. This file checks that interpretation by deriving parallelism
from a compatible chart atlas and the vector-field formula for dω. It also
checks closedness in the reverse direction.

All Lie brackets, derivatives and inner products below are from the same
smooth manifold and Riemannian metric used in the rigidity statements.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000

open Filter PoincareMT KahlerRigidity KahlerRigidity.Liu
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.PaperSupplement

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X}

local notation "IR" => 𝓡 m
local notation "Tg" => TangentSpace IR
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "br" => VectorField.mlieBracket IR

abbrev SmoothAt (U : ((y : X) → Tg y)) (x : X) :=
  ContMDiffAt IR ((IR).prod 𝓘(ℝ, E)) ∞ (T% U) x

structure HermitianData (g : RiemannianMetric m X) where
  J : (x : X) → Tg x →L[ℝ] Tg x
  sq : ∀ x v, J x (J x v) = -v
  orthogonal : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w
  smooth : ∀ (U : ((y : X) → Tg y)) (x : X), SmoothAt (m:=m) U x → SmoothAt (m:=m) (fun y => J y (U y)) x

namespace HermitianData
variable (H : HermitianData g) (D : LeviCivitaData g)
  {x : X}

def turn (U : ((y : X) → Tg y)) : ((y : X) → Tg y) := fun x => H.J x (U x)

def omega (x : X) (v w : Tg x) := g.inner x (H.J x v) w

theorem skew (p : X) (v w : Tg p) :
    g.inner p (H.J p v) w = -g.inner p v (H.J p w) := by
  have h := H.orthogonal p v (H.J p w)
  rw [H.sq,map_neg] at h
  linarith only [h]

theorem omega_swap (p : X) (v w : Tg p) : H.omega p v w = -H.omega p w v := by
  rw [omega,omega,H.skew,g.symm p v]

/-- One cyclic summand of the usual exterior derivative on vector fields. -/
def exteriorTerm (x : X) (U V W : ((y : X) → Tg y)) : ℝ :=
  mvfderiv IR (fun y => H.omega y (V y) (W y)) x (U x) - H.omega x (br U V x) (W x)

/-- Vanishing of dω, tested on locally smooth vector fields. -/
def Closed : Prop :=
  ∀ x : X, ∀ U V W : ((y : X) → Tg y), SmoothAt (m:=m) U x → SmoothAt (m:=m) V x → SmoothAt (m:=m) W x →
    H.exteriorTerm x U V W + H.exteriorTerm x V W U + H.exteriorTerm x W U V = 0

/-- Pair the covariant derivative of J with a third vector. -/
def A (x : X) (U V W : ((y : X) → Tg y)) : ℝ :=
  g.inner x (D.connection (H.turn V) x (U x) - H.J x (D.connection V x (U x))) (W x)

private theorem torsion {U V : (y : X) → Tg y} (hu : SmoothAt (m:=m) U x) (hv : SmoothAt (m:=m) V x) :
    br U V x = D.connection V x (U x) - D.connection U x (V x) :=
  (D.connection.torsion_eq_zero_iff.mp D.torsion_eq_zero
    (hu.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))).symm

private theorem derivative {V W : (y : X) → Tg y} (U : ((y : X) → Tg y)) (hv : SmoothAt (m:=m) V x) (hw : SmoothAt (m:=m) W x) :
    mvfderiv IR (fun y => H.omega y (V y) (W y)) x (U x) =
      g.inner x (D.connection (H.turn V) x (U x)) (W x) +
      g.inner x (H.J x (V x)) (D.connection W x (U x)) :=
  D.mvfderiv_inner U ((H.smooth V x hv).mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))

theorem A_skew {V W : (y : X) → Tg y} (U : ((y : X) → Tg y)) (hv : SmoothAt (m:=m) V x) (hw : SmoothAt (m:=m) W x) :
    H.A D x U V W = -H.A D x U W V := by
  have he : (fun y => H.omega y (V y) (W y)) = -(fun y => H.omega y (W y) (V y)) :=
    funext (fun y => H.omega_swap y _ _)
  have h := H.derivative D U hv hw
  rw [he,mvfderiv_neg,neg_apply,H.derivative D U hw hv,
      g.symm x (H.J x (W x)),g.symm x (H.J x (V x))] at h
  simp only [A,map_sub,sub_apply,H.skew]
  linarith only [h]

theorem A_turn {V W : (y : X) → Tg y} (U : ((y : X) → Tg y)) (hv : SmoothAt (m:=m) V x) (hw : SmoothAt (m:=m) W x) :
    H.A D x U V (H.turn W) = -H.A D x U W (H.turn V) := by
  have he : (fun y => g.inner y (H.turn V y) (H.turn W y)) =
      (fun y => g.inner y (V y) (W y)) := funext fun y => H.orthogonal y _ _
  have h := D.mvfderiv_inner U (Y:=H.turn V) (Z:=H.turn W)
    ((H.smooth V x hv).mdifferentiableAt (by simp))
    ((H.smooth W x hw).mdifferentiableAt (by simp))
  rw [he,D.mvfderiv_inner U (hv.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp)), g.symm x (H.turn V x),g.symm x (V x)] at h
  simp only [LeviCivitaData.covariantDerivativeOnFields,turn] at h
  simp only [A,map_sub,sub_apply,turn,H.orthogonal]
  linarith only [h]

theorem A_both {V W : (y : X) → Tg y} (U : ((y : X) → Tg y)) (hv : SmoothAt (m:=m) V x) (hw : SmoothAt (m:=m) W x) :
    H.A D x U (H.turn V) (H.turn W) = -H.A D x U V W := by
  have h := H.A_turn D U (V:=H.turn V) (W:=W) (H.smooth _ _ hv) hw
  have hj : H.turn (H.turn V) x = -V x := H.sq _ _
  rw [h]
  have ha := H.A_skew D U hv hw
  unfold A at ha ⊢
  rw [hj,map_neg]
  linarith only [ha]

theorem cyclic_identity {U V W : (y : X) → Tg y} (hu : SmoothAt (m:=m) U x) (hv : SmoothAt (m:=m) V x) (hw : SmoothAt (m:=m) W x) :
    H.exteriorTerm x U V W + H.exteriorTerm x V W U + H.exteriorTerm x W U V =
      H.A D x U V W + H.A D x V W U + H.A D x W U V := by
  unfold exteriorTerm
  rw [H.derivative D U hv hw,H.derivative D V hw hu,H.derivative D W hu hv,
    torsion D hu hv,torsion D hv hw,torsion D hw hu]
  simp only [A,omega,map_sub,sub_apply]
  rw [g.symm x (H.J x (V x)),g.symm x (H.J x (W x)),g.symm x (H.J x (U x)),
    H.skew x (D.connection U x (V x)),H.skew x (D.connection V x (W x)),
    H.skew x (D.connection W x (U x))]
  ring

/-- The Nijenhuis tensor in terms of real Lie brackets. -/
def N (x : X) (U V : ((y : X) → Tg y)) : Tg x :=
  br (H.turn U) (H.turn V) x - br U V x -
    H.J x (br (H.turn U) V x) - H.J x (br U (H.turn V) x)

private theorem N_pair {U V : (y : X) → Tg y} (hu : SmoothAt (m:=m) U x) (hv : SmoothAt (m:=m) V x) (W : ((y : X) → Tg y)) :
    g.inner x (H.N x U V) (H.J x (W x)) =
      H.A D x (H.turn U) V (H.turn W) - H.A D x (H.turn V) U (H.turn W)
      - H.A D x U V W + H.A D x V U W := by
  have hju : SmoothAt (m:=m) (H.turn U) x := H.smooth U x hu
  have hjv : SmoothAt (m:=m) (H.turn V) x := H.smooth V x hv
  unfold N
  rw [torsion D hju hjv,torsion D hu hv,torsion D hju hv,torsion D hu hjv]
  simp only [A,map_sub,sub_apply,turn,H.orthogonal]
  rw [H.skew x (D.connection V x (U x)),H.skew x (D.connection U x (V x))]
  ring

private theorem scalar_N {U V : (y : X) → Tg y} {f h : X → ℝ} (hf : ContMDiffAt IR R ∞ f x)
    (hh : ContMDiffAt IR R ∞ h x)
    (hcr : ∀ᶠ y in 𝓝 x, ∀ v, mvfderiv IR f y (H.J y v) = -mvfderiv IR h y v ∧
      mvfderiv IR h y (H.J y v) = mvfderiv IR f y v)
    (hu : SmoothAt (m:=m) U x) (hv : SmoothAt (m:=m) V x) :
    mvfderiv IR f x (H.N x U V) = 0 := by
  have hju : SmoothAt (m:=m) (H.turn U) x := H.smooth U x hu
  have hjv : SmoothAt (m:=m) (H.turn V) x := H.smooth V x hv
  have ef (Z : (y : X) → Tg y) :
      (fun y => mvfderiv IR f y (H.turn Z y)) =ᶠ[𝓝 x] -(fun y => mvfderiv IR h y (Z y)) :=
    hcr.mono fun y hy => (hy _).1
  have eh (Z : (y : X) → Tg y) :
      (fun y => mvfderiv IR h y (H.turn Z y)) =ᶠ[𝓝 x] (fun y => mvfderiv IR f y (Z y)) :=
    hcr.mono fun y hy => (hy _).2
  have bracket (Z T : (y : X) → Tg y) (hz : SmoothAt (m:=m) Z x) (ht : SmoothAt (m:=m) T x)
      {l : X → ℝ} (hl : ContMDiffAt IR R ∞ l x) :=
    Poincare.Manifold.VectorField.mfderiv_mlieBracket_eq_commutator_of_contMDiffAt Z T x hl
      (hz.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  simp only [N,map_sub,(hcr.self_of_nhds _).1]
  rw [bracket _ _ hju hjv hf,bracket _ _ hu hv hf,bracket _ _ hju hv hh,
    bracket _ _ hu hjv hh,Poincare.mvfderiv_eq_of_eventuallyEq (ef V),
    Poincare.mvfderiv_eq_of_eventuallyEq (ef U),Poincare.mvfderiv_eq_of_eventuallyEq (eh U),
    Poincare.mvfderiv_eq_of_eventuallyEq (eh V)]
  simp only [mvfderiv_neg,neg_apply]
  ring

variable {n : ℕ}
local notation "CVec" => (Fin n → ℂ)

omit [IsManifold (𝓡 m) ∞ X] in
private theorem scalar_deriv {F : X → CVec}
    (hf : MDifferentiableAt IR 𝓘(ℝ, CVec) F x)
    (L : CVec →L[ℝ] ℝ) (w : Tg x) :
    mvfderiv IR (L ∘ F) x w = L (mvfderiv IR F x w) := by
  rw [mvfderiv_comp (g:=⇑L) (f:=F) x L.differentiableAt.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

omit [IsManifold (𝓡 m) ∞ X] in
private theorem vector_deriv {F : X → CVec}
    (hf : MDifferentiableAt IR 𝓘(ℝ, CVec) F x)
    (L : CVec →L[ℝ] ℂ) (w : Tg x) :
    mvfderiv IR (L ∘ F) x w = L (mvfderiv IR F x w) := by
  unfold mvfderiv
  rw [mfderiv_comp (g:=⇑L) (f:=F) x
    (show MDifferentiableAt 𝓘(ℝ, CVec) 𝓘(ℝ, ℂ) L (F x) from
      L.differentiableAt.mdifferentiableAt) hf]
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
  rfl

/-- Ordinary compatibility of complex coordinates with the smooth manifold
and its given almost complex structure, imposed locally near each centre. -/
def Compatible (n : ℕ) [ChartedSpace (Fin n → ℂ) X] : Prop :=
  ∀ p : X, let c := chartAt (Fin n → ℂ) p
    Function.Injective (mvfderiv IR c p) ∧
    ∀ᶠ y in 𝓝 p, ContMDiffAt IR 𝓘(ℝ, Fin n → ℂ) ∞ c y ∧
      ∀ w, mvfderiv IR c y (H.J y w) = Complex.I • mvfderiv IR c y w

variable [ChartedSpace (Fin n → ℂ) X]

theorem N_zero {U V : (y : X) → Tg y} (ha : H.Compatible n)
    (hu : SmoothAt (m:=m) U x) (hv : SmoothAt (m:=m) V x) : H.N x U V = 0 := by
  let c := chartAt CVec x
  obtain ⟨hinj,hnear⟩ := ha x
  have hcx : ContMDiffAt IR 𝓘(ℝ, CVec) ∞ c x := hnear.self_of_nhds.1
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (mvfderiv IR c x (H.N x U V))
  let T : CVec →L[ℝ] ℝ :=
    -L.comp ((Complex.I • (ContinuousLinearMap.id ℂ CVec)).restrictScalars ℝ)
  have hT (z : CVec) : T z = -L (Complex.I • z) := rfl
  have hcr : ∀ᶠ y in 𝓝 x, ∀ v,
      mvfderiv IR (L ∘ c) y (H.J y v) = -mvfderiv IR (T ∘ c) y v ∧
      mvfderiv IR (T ∘ c) y (H.J y v) = mvfderiv IR (L ∘ c) y v := by
    filter_upwards [hnear] with y hy v
    have hc : MDifferentiableAt IR 𝓘(ℝ, CVec) c y := hy.1.mdifferentiableAt (by simp)
    have he : mvfderiv IR c y (H.J y v) = Complex.I • mvfderiv IR c y v := hy.2 v
    simp only [scalar_deriv hc,he,hT,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg,and_self]
  have he := H.scalar_N (f:=L ∘ c) (h:=T ∘ c)
    (L.contDiff.contMDiff.contMDiffAt.comp x hcx)
    (T.contDiff.contMDiff.contMDiffAt.comp x hcx) hcr hu hv
  rw [scalar_deriv (hcx.mdifferentiableAt (by simp)),hL] at he
  apply hinj
  rw [map_zero]
  exact norm_eq_zero.mp he

/-- Combine dω = 0 with N = 0 to recover ∇J = 0. -/
theorem A_zero {U V W : (y : X) → Tg y} (ha : H.Compatible n) (hc : H.Closed)
    (hu : SmoothAt (m:=m) U x) (hv : SmoothAt (m:=m) V x) (hw : SmoothAt (m:=m) W x) :
    H.A D x U V W = 0 := by
  have hjv : SmoothAt (m:=m) (H.turn V) x := H.smooth V x hv
  have hjw : SmoothAt (m:=m) (H.turn W) x := H.smooth W x hw
  have h₁ := (H.cyclic_identity D hu hv hw).symm.trans (hc x U V W hu hv hw)
  have h₂ := (H.cyclic_identity D hu hjv hjw).symm.trans (hc x _ _ _ hu hjv hjw)
  rw [H.A_both D U hv hw,H.A_skew D _ hjw hu,H.A_turn D _ hu hw,
    H.A_turn D _ hu hv] at h₂
  have h₃ := H.N_pair D hv hw U
  rw [H.N_zero ha hv hw,map_zero,zero_apply,H.A_skew D _ hv hu] at h₃
  linarith only [h₁,h₂,h₃]

theorem parallel (ha : H.Compatible n) (hc : H.Closed)
    (V : (y : X) → Tg y) (x : X) (hv : SmoothAt (m:=m) V x) (w : Tg x) :
    D.connection (fun y => H.J y (V y)) x w = H.J x (D.connection V x w) := by
  let v := D.connection (H.turn V) x w - H.J x (D.connection V x w)
  have hu : SmoothAt (m:=m) (FiberBundle.extend E w) x := FiberBundle.contMDiffAt_extend IR E w
  have hw : SmoothAt (m:=m) (FiberBundle.extend E v) x := FiberBundle.contMDiffAt_extend IR E v
  have he := H.A_zero D ha hc hu hv hw
  unfold A at he
  simp only [FiberBundle.extend_apply_self] at he
  apply sub_eq_zero.mp
  by_contra hn
  exact (g.pos x v hn).ne' he

def toParallel (ha : H.Compatible n) (hc : H.Closed) : ParallelComplexStructure D where
  J := H.J
  sq := H.sq
  isometry := H.orthogonal
  smooth := H.smooth
  parallel := H.parallel D ha hc

theorem toParallel_atlas (ha : H.Compatible n) (hc : H.Closed) :
    (H.toParallel D ha hc).AtlasCompatible n :=
  fun x => (ha x).2.self_of_nhds

variable {D : LeviCivitaData g} (K : ParallelComplexStructure D)

def fromParallel : HermitianData g where
  J := K.J
  sq := K.sq
  orthogonal := K.isometry
  smooth := K.smooth

theorem closed_of_parallel : (fromParallel K).Closed := by
  intro x U V W hu hv hw
  rw [(fromParallel K).cyclic_identity D hu hv hw]
  unfold A turn
  simp only [fromParallel,K.parallel _ x hu,K.parallel _ x hv,K.parallel _ x hw,
    sub_self,map_zero,zero_apply,add_zero]

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem compatible_of_atlas [T3Space X] [ConnectedSpace X] (ha : K.AtlasCompatible n) :
    (fromParallel K).Compatible n := by
  let _ := g.toMetricSpace
  intro x
  let c := chartAt CVec x
  have hcx : x ∈ c.source := mem_chart_source _ _
  refine ⟨(K.bijective_chartAt_mvfderiv ha (K.real_dimension_of_atlas ha x) x hcx).1,?_⟩
  filter_upwards [c.open_source.mem_nhds hcx] with y hy
  have hc : MDifferentiableOn 𝓘(ℂ, CVec) 𝓘(ℂ, CVec) c c.source :=
    (mdifferentiable_chart (I:=𝓘(ℂ, CVec)) x).1
  have hs := K.contMDiffAt_chart_of_holomorphic ha c hc hy
  refine ⟨hs,?_⟩
  intro w
  ext i : 1
  let L : CVec →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h := (K.smooth_and_linear_on ha c.open_source
    (L.differentiable.mdifferentiable.comp_mdifferentiableOn hc)).2 y hy w
  let T := L.restrictScalars ℝ
  change mvfderiv IR (T ∘ c) y (K.J y w) = Complex.I * mvfderiv IR (T ∘ c) y w at h
  rw [vector_deriv (hs.mdifferentiableAt (by simp)) T,
    vector_deriv (hs.mdifferentiableAt (by simp)) T] at h
  exact h

end HermitianData
end KahlerRigidity.PaperSupplement
