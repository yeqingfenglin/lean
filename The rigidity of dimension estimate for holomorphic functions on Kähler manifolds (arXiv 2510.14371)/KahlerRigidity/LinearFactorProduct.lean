import KahlerRigidity.LinearFactorAtlas
import KahlerRigidity.LinearFactorJoint
import KahlerRigidity.ExtremalFactor
import KahlerRigidity.HolomorphicFlowLevel

/-!
# The metric, smooth and holomorphic splittings on one fiber

The product and its inverse are smooth in the real atlases and
holomorphic in the complex atlases. The same equivalence has the
Pythagorean distance formula. Its first coordinate is also a smooth
retraction onto the original level set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Topology PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff

namespace KahlerRigidity.LinearFactor
open Liu

variable {m n : ℕ} {X Z : Type*} [MetricSpace X] [MetricSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z] [IsManifold (𝓡 n) ∞ Z]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "I₀" => (𝓡 m)
local notation "I₁" => (𝓡 n)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

/-- Data of two parallel gradients splitting off a complex line. -/
structure Frame (D : LeviCivitaData g) (Z : Type*) [MetricSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z] [IsManifold (𝓡 n) ∞ Z] where
  e : Z × ℂ ≃ X
  smooth : ContMDiff ((I₁).prod Iℂ) I₀ ∞ e
  inverse : ContMDiff I₀ ((I₁).prod Iℂ) ∞ e.symm
  metric : ∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2
  u : X → ℝ
  v : X → ℝ
  U : ParallelTranslation D u
  V : ParallelTranslation D v
  u₀ : ℝ
  v₀ : ℝ
  coord : ∀ x z, u (e (x,z)) = u₀ + z.re ∧ v (e (x,z)) = v₀ + z.im
  flow : ∀ x z, e (x,z) = U.action V (e (x,0)) z

namespace Frame

variable (S : Frame (n:=n) D Z)

def incl : Z → X := fun x => S.e (x,0)
def proj : X → Z := fun x => (S.e.symm x).1
def coordC : X → ℂ := fun x => (S.e.symm x).2

theorem smooth_incl : ContMDiff I₁ I₀ ∞ S.incl :=
  S.smooth.comp (contMDiff_id.prodMk contMDiff_const)

theorem smooth_proj : ContMDiff I₀ I₁ ∞ S.proj := S.inverse.fst

theorem smooth_coordC : ContMDiff I₀ Iℂ ∞ S.coordC := S.inverse.snd

@[simp] theorem proj_incl (x : Z) : S.proj (S.incl x) = x := by simp [proj,incl]
@[simp] theorem coordC_incl (x : Z) : S.coordC (S.incl x) = 0 := by simp [coordC,incl]

@[simp] theorem u_incl (x : Z) : S.u (S.incl x) = S.u₀ := by
  simp [incl, (S.coord x 0).1]
@[simp] theorem v_incl (x : Z) : S.v (S.incl x) = S.v₀ := by
  simp [incl, (S.coord x 0).2]

theorem isometry : Isometry S.incl := by
  apply Isometry.of_dist_eq
  intro x y
  have hh := S.metric x y 0 0
  rw [dist_self] at hh
  change dist (S.e (x,0)) (S.e (y,0)) = _
  nlinarith [dist_nonneg (x:=S.e (x,0)) (y:=S.e (y,0)),dist_nonneg (x:=x) (y:=y)]

theorem inj (x : Z) : Function.Injective (mfderiv I₁ I₀ S.incl x) := by
  have h := mfderiv_comp x (S.smooth_proj.mdifferentiable (by simp) (S.incl x))
    (S.smooth_incl.mdifferentiable (by simp) x)
  have he : S.proj ∘ S.incl = id := funext S.proj_incl
  rw [he,mfderiv_id] at h
  intro a b hab
  have h' := congrArg (mfderiv I₀ I₁ S.proj (S.incl x)) hab
  change ((mfderiv I₀ I₁ S.proj (S.incl x)).comp (mfderiv I₁ I₀ S.incl x)) a = _ at h'
  rw [← h] at h'
  exact h'.trans (DFunLike.congr_fun h b).symm

/-- Compatibility of the two flows with the ambient complex structure. -/
def Conjugate (K : ParallelComplexStructure D) : Prop :=
  ∀ x, D.gradient S.v x = K.J x (D.gradient S.u x)

end Frame

section Product

universe u
variable {r : ℕ}

local notation "L₀" => (𝓡 (2*r))
local notation "L₁" => (𝓡 (2*r+1+1))
local notation "J₀" => 𝓘(ℂ, Fin r → ℂ)
local notation "J₁" => 𝓘(ℂ, Fin (r+1) → ℂ)
local notation "Jℂ" => 𝓘(ℂ, ℂ)

/-- The actual fiber, with both induced atlases and the common
isometric product equivalence. -/
theorem product (Y : KahlerFactor.{u} (r+1))
    {f : Y.X → ℂ} (hf : f ∈ O (r+1) Y.p 1) (hne : ∃ q, f q ≠ f Y.p) :
    let Z := {x : Y.X // f x = f Y.p}
    ∃ a : ChartedSpace (EuclideanSpace ℝ (Fin (2*r))) Z, letI := a
    ∃ b : IsManifold L₀ ∞ Z, letI := b
    ∃ c : ChartedSpace (Fin r → ℂ) Z, letI := c
    IsManifold J₀ 1 Z ∧ CompleteSpace Z ∧ SimplyConnectedSpace Z ∧
    ∃ S : Frame (n:=2*r) Y.D Z, S.Conjugate Y.K ∧
      (∀ x, S.incl x = x.val) ∧
      MDifferentiable ((J₀).prod Jℂ) J₁ S.e ∧ MDifferentiable J₁ ((J₀).prod Jℂ) S.e.symm := by
  let Z := {x : Y.X // f x = f Y.p}
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2*r+1+1))) Y.X := Y.realCharts
  let _ : IsManifold L₁ ∞ Y.X := Y.smooth
  have hnc : NoncompactSpace Y.X := by
    apply not_compactSpace_iff.mp
    intro h
    obtain ⟨q,hq⟩ := hne
    exact hq (hf.1.apply_eq_of_compactSpace q Y.p)
  obtain ⟨c,hc,⟨U⟩,⟨V⟩,hJ⟩ := Y.K.linear_translations (m:=2*r+1)
    Y.compatible (by omega) Y.complete Y.intrinsic Y.nonnegative hf hne
  let u := fun x => c * (f x).re
  let v := fun x => c * (f x).im
  have ho (x : Y.X) : Y.g.inner x (Y.D.gradient u x) (Y.D.gradient v x) = 0 := by
    have h := Y.K.skew x (Y.D.gradient u x) (Y.D.gradient u x)
    rw [Y.g.symm x (Y.K.J x _)] at h
    rw [show Y.D.gradient v x = Y.K.J x (Y.D.gradient u x) from hJ x]
    linarith only [h]
  obtain ⟨e,he,hcoord,hdist,hflow⟩ := U.split_pair V Y.complete Y.intrinsic ho Y.p
  let b : Z ≃ {x : Y.X // u x = u Y.p ∧ v x = v Y.p} :=
    Equiv.subtypeEquivRight fun x => by
      change f x = f Y.p ↔ c * (f x).re = c * (f Y.p).re ∧ c * (f x).im = c * (f Y.p).im
      rw [mul_right_inj' hc.ne',mul_right_inj' hc.ne']
      exact Complex.ext_iff
  let E := (b.prodCongr (Equiv.refl ℂ)).trans e
  let B : Y.X → ℂ := fun x => (c : ℂ) * (f x - f Y.p)
  have hB (x : Z) (z : ℂ) : B (E (x,z)) = z := by
    obtain ⟨h₁,h₂⟩ := hcoord (b x) z
    change (c : ℂ) * (f (e (b x,z)) - f Y.p) = z
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.sub_re,Complex.sub_im,zero_mul,add_zero,sub_zero,mul_sub] <;>
      linarith only [h₁,h₂]
  have hE₀ (x : Z) : E (x,0) = x.val := he (b x)
  have hA (x : Z) (z : ℂ) : E (x,z) = U.action V x.val z := hflow (b x) z
  have hE : (E : Z × ℂ → Y.X) = (fun p : Y.X × ℂ => U.action V p.1 p.2) ∘
      (fun p : Z × ℂ => (p.1.val,p.2)) := funext fun p => hA p.1 p.2
  have hproj : (fun x => (E.symm x).1.val) =
      (fun x => U.action V x (-B x)) := by
    funext x
    obtain ⟨⟨y,z⟩,rfl⟩ := E.surjective x
    rw [E.symm_apply_apply, hB, hA, U.action_add, neg_add_cancel, U.action_zero]
  have hsnd : (fun x => (E.symm x).2) = B := by
    funext x
    obtain ⟨⟨y,z⟩,rfl⟩ := E.surjective x
    rw [E.symm_apply_apply, hB]
  have hB' : MDifferentiable J₁ Jℂ B :=
    mdifferentiable_const.mul (hf.1.sub mdifferentiable_const)
  have hB'' : ContMDiff L₁ Iℂ ∞ B := (Y.K.smooth_and_linear Y.compatible hB').1
  have hP (x : Y.X) : f x = f Y.p ↔ B x = 0 := by simp [B,hc.ne',sub_eq_zero]
  have hhol := holomorphic_action (m:=2*r+1) Y.K U V Y.compatible rfl hJ
  have hsm := smooth_action U V
  obtain ⟨a,hm,hi,hinto⟩ := RealLevel.atlas_of_sections (n:=2*r+1+1) (r:=2*r) rfl B hB''
    (P:=fun x => f x = f Y.p) hP (fun x => ⟨fun z => E (x,z),by
      simp_rw [hA]
      exact hsm.comp (contMDiff_const.prodMk contMDiff_id),hE₀ x,hB x⟩)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2*r))) Z := a
  let _ : IsManifold L₀ ∞ Z := hm
  obtain ⟨a',hm',hi',hinto'⟩ := HolomorphicLevel.atlas_of_sections (r:=r) rfl B hB'
    (P:=fun x => f x = f Y.p) hP (fun x => ⟨fun z => E (x,z),by
      simp_rw [hA]
      exact U.holomorphic_orbit V Y.K Y.compatible hJ x.val,hE₀ x,hB x⟩)
  let _ : ChartedSpace (Fin r → ℂ) Z := a'
  have hmet (x y : Z) (z w : ℂ) : dist (E (x,z)) (E (y,w))^2 =
      dist x y^2 + dist z w^2 := hdist (b x) (b y) z w
  have hsc : SimplyConnectedSpace Z := by
    obtain ⟨H,_⟩ := ParallelTranslation.product_homeomorph E hmet
    exact ParallelTranslation.simply_connected_fiber H
  have hcl : IsClosed {x | f x = f Y.p} := isClosed_eq hf.1.continuous continuous_const
  have : ProperSpace Y.X := proper_of_complete Y.complete Y.intrinsic
  have hs : ContMDiff ((L₀).prod Iℂ) L₁ ∞ E := by
    rw [hE]
    exact hsm.comp ((hi.comp contMDiff_fst).prodMk contMDiff_snd)
  have ht : ContMDiff L₁ ((L₀).prod Iℂ) ∞ E.symm := by
    have hp : ContMDiff L₁ L₀ ∞ (fun x => (E.symm x).1) := by
      apply hinto
      change ContMDiff L₁ L₁ ∞ (fun x => (E.symm x).1.val)
      rw [hproj]
      exact hsm.comp (contMDiff_id.prodMk hB''.neg)
    exact hp.prodMk (show ContMDiff L₁ Iℂ ∞ (fun x => (E.symm x).2) by rwa [hsnd])
  let S : Frame (n:=2*r) Y.D Z :=
    ⟨E,hs,ht,hmet,u,v,U,V,u Y.p,v Y.p,fun x => hcoord (b x),fun x z => by
      rw [hE₀, hA]⟩
  refine ⟨a,hm,a',hm',hcl.completeSpace_coe,hsc,S,hJ,hE₀,?_,?_⟩
  · change MDifferentiable ((J₀).prod Jℂ) J₁ E
    rw [hE]
    exact hhol.comp ((hi'.comp mdifferentiable_fst).prodMk mdifferentiable_snd)
  have hp : MDifferentiable J₁ J₀ (fun x => (E.symm x).1) := by
    apply hinto'
    change MDifferentiable J₁ J₁ (fun x => (E.symm x).1.val)
    rw [hproj]
    exact hhol.comp (mdifferentiable_id.prodMk hB'.neg)
  exact hp.prodMk (show MDifferentiable J₁ Jℂ (fun x => (E.symm x).2) by rwa [hsnd])

end Product

end KahlerRigidity.LinearFactor
