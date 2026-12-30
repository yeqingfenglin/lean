import KahlerRigidity.LinearFactorTangent

/-!
# Naturality of the Lie bracket along the zero section

Related fields have related brackets, as seen by differentiating
arbitrary smooth scalar functions twice. This also applies to fields
which are only differentiable at the point in question.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Filter Topology PoincareMT PoincareMT.RiemannianMetric
open scoped Manifold ContDiff Bundle

namespace KahlerRigidity.LinearFactor.Frame
open Liu

variable {m n : ℕ} {X Z : Type*} [MetricSpace X] [MetricSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z] [IsManifold (𝓡 n) ∞ Z]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}
  (S : Frame (n:=n) D Z)

local notation "I₀" => (𝓡 m)
local notation "I₁" => (𝓡 n)
local notation "Iℂ" => 𝓘(ℝ, ℂ)

open VectorField

/-- Agreement as vector fields along a germ of the inclusion. -/
def Related (T : (x : Z) → TangentSpace I₁ x) (A : (p : X) → TangentSpace I₀ p) (x : Z) : Prop :=
  ∀ᶠ y in 𝓝 x, mfderiv I₁ I₀ S.incl y (T y) = A (S.incl y)

theorem related_extend (T : (x : Z) → TangentSpace I₁ x) (x : Z) :
    S.Related T (S.extend T) x :=
  Eventually.of_forall fun y => (S.extend_incl T y).symm

private theorem tangent_ext {p : X} {u v : TangentSpace I₀ p}
    (h : ∀ f : X → ℝ, ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ f p →
      mvfderiv I₀ f p u = mvfderiv I₀ f p v) : u = v := by
  let c := chartAt (EuclideanSpace ℝ (Fin m)) p
  have hp : p ∈ c.source := mem_chart_source _ _
  have hc : ContMDiffAt I₀ I₀ ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hp
  apply (mdifferentiable_chart (I:=I₀) p).mfderiv_injective hp
  change @Eq (EuclideanSpace ℝ (Fin m)) (mfderiv I₀ I₀ c p u) (mfderiv I₀ I₀ c p v)
  ext i
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h' := h (L ∘ c) (L.contDiff.contDiffAt.contMDiffAt.comp _ hc)
  rw [mvfderiv_comp p L.differentiableAt.mdifferentiableAt (hc.mdifferentiableAt (by simp))] at h'
  have hL : mvfderiv I₀ L (c p) = L := by
    unfold mvfderiv
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [hL] at h'
  exact h'

private theorem diff_eval {f : X → ℝ} {A : (p : X) → TangentSpace I₀ p} {p : X}
    (hf : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ f p)
    (hA : MDifferentiableAt I₀ (I₀).tangent (T% A) p) :
    MDifferentiableAt I₀ 𝓘(ℝ, ℝ) (fun y => mvfderiv I₀ f y (A y)) p := by
  have hd := (hf.mfderiv_const (m:=∞) (by simp)).mdifferentiableAt (by simp)
  have h := hd.clm_apply_of_inCoordinates hA (hf.mdifferentiableAt (by simp))
  rw [mdifferentiableAt_totalSpace] at h
  convert h.2 using 1
  funext y
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  simp
  rfl

variable {T W : (x : Z) → TangentSpace (𝓡 n) x} {A B : (p : X) → TangentSpace (𝓡 m) p} {x : Z}

theorem Related.at_point {S : Frame (n:=n) D Z} (h : S.Related T A x) :
    mfderiv I₁ I₀ S.incl x (T x) = A (S.incl x) := by
  unfold Related at h
  exact h.self_of_nhds

theorem restrict_deriv {f : X → ℝ} {k : Z → ℝ}
    (hf : MDifferentiableAt I₀ 𝓘(ℝ, ℝ) f (S.incl x))
    (he : k =ᶠ[𝓝 x] f ∘ S.incl) (v : TangentSpace I₁ x) :
    mvfderiv I₁ k x v = mvfderiv I₀ f (S.incl x) (mfderiv I₁ I₀ S.incl x v) := by
  have hh : mvfderiv I₁ k x = mvfderiv I₁ (f ∘ S.incl) x :=
    he.mfderiv_eq (I:=I₁) (I':=𝓘(ℝ,ℝ))
  rw [hh, mvfderiv_comp x hf (S.smooth_incl.mdifferentiable (by simp) x)]
  rfl

private theorem restrict_iterated {f : X → ℝ}
    (hf : ContMDiffAt I₀ 𝓘(ℝ, ℝ) ∞ f (S.incl x))
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) (S.incl x))
    (rV : S.Related T A x) (rW : S.Related W B x) :
    mvfderiv I₁ (fun y => mvfderiv I₁ (f ∘ S.incl) y (W y)) x (T x) =
      mvfderiv I₀ (fun p => mvfderiv I₀ f p (B p)) (S.incl x) (A (S.incl x)) := by
  have hv : mfderiv I₁ I₀ S.incl x (T x) = A (S.incl x) := rV.at_point
  rw [← hv]
  apply S.restrict_deriv (diff_eval hf hB)
  have h₁ := hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have h₂ := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h₁
  filter_upwards [rW, (S.smooth_incl x).continuousAt.eventually h₂] with y hy hy'
  rw [mvfderiv_comp y (hy'.mdifferentiableAt (by simp))
    (S.smooth_incl.mdifferentiable (by simp) y),ContinuousLinearMap.comp_apply, hy]
  rfl

theorem related_bracket (hV : MDifferentiableAt I₁ (I₁).tangent (T% T) x)
    (hW : MDifferentiableAt I₁ (I₁).tangent (T% W) x)
    (hA : MDifferentiableAt I₀ (I₀).tangent (T% A) (S.incl x))
    (hB : MDifferentiableAt I₀ (I₀).tangent (T% B) (S.incl x))
    (rV : S.Related T A x) (rW : S.Related W B x) :
    mfderiv I₁ I₀ S.incl x (mlieBracket I₁ T W x) =
      mlieBracket I₀ A B (S.incl x) := by
  apply tangent_ext
  intro f hf
  rw [← S.restrict_deriv (hf.mdifferentiableAt (by simp)) EventuallyEq.rfl,
    Poincare.Manifold.VectorField.mfderiv_mlieBracket_eq_commutator_of_contMDiffAt
      _ _ _ (hf.comp x (S.smooth_incl x)) hV hW,
    Poincare.Manifold.VectorField.mfderiv_mlieBracket_eq_commutator_of_contMDiffAt
      _ _ _ hf hA hB,
    S.restrict_iterated hf hB rV rW, S.restrict_iterated hf hA rW rV]

end KahlerRigidity.LinearFactor.Frame
