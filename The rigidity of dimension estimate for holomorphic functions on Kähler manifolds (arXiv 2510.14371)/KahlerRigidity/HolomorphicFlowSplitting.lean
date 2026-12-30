import KahlerRigidity.HolomorphicFlowAction
import KahlerRigidity.ComplexLine

/-!
# Holomorphic complex lines in the metric splitting

For every nonconstant function of linear growth the ambient manifold is
the metric product of a level set and the complex line. The lines are
entire for the original atlas compatibility assumption. When the inverse
charts are real differentiable as well, the forward product map extends
holomorphically to the ambient product, and the two inverse coordinates
are holomorphic as maps into the ambient manifold and the complex line.
This formulation does not presuppose an atlas on the level set.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open PoincareMT PoincareMT.RiemannianMetric Set
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding ParallelTranslation

variable {m n : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [NoncompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f : X → ℂ}


local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

/-- The normalized complex lines of the splitting are holomorphic.
The last clause states holomorphicity of the two ambient maps when the
complex charts are also real manifold charts in the inverse direction. -/
theorem linear_holomorphic_splitting
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hf : f ∈ O n p 1)
    (hne : ∃ q, f q ≠ f p) :
    ∃ c : ℝ, 0 < c ∧ ∃ e : ({x : X // f x = f p} × ℂ) ≃ X,
      (∀ x, e (x,0) = x.val) ∧
      (∀ x z, (c : ℂ) * (f (e (x,z)) - f p) = z) ∧
      (∀ x y z w, dist (e (x,z)) (e (y,w))^2 = dist x y^2 + dist z w^2) ∧
      (∀ x, MDifferentiable Iℂ Iₙ (fun z => e (x,z))) ∧
      (RealInverseCharts (m+1) n X →
        ∃ A : X × ℂ → X, (∀ (x : {x : X // f x = f p}) z, A (x.val,z) = e (x,z)) ∧
          MDifferentiable ((Iₙ).prod Iℂ) Iₙ A ∧
          MDifferentiable Iₙ ((Iₙ).prod Iℂ)
            (fun x => ((e.symm x).1.val, (e.symm x).2))) := by
  obtain ⟨c,hc',⟨U⟩,⟨V⟩,hJ⟩ := K.linear_translations ha (by omega) hc hd hb hf hne
  let u := fun x => c * (f x).re
  let v := fun x => c * (f x).im
  have ho (x : X) : g.inner x (D.gradient u x) (D.gradient v x) = 0 := by
    have h := K.skew x (D.gradient u x) (D.gradient u x)
    rw [g.symm x (K.J x _)] at h
    rw [show D.gradient v x = K.J x (D.gradient u x) from hJ x]
    linarith only [h]
  obtain ⟨e,he,hcoord,hdist,hflow⟩ := U.split_pair V hc hd ho p
  let b : {x : X // f x = f p} ≃ {x : X // u x = u p ∧ v x = v p} :=
    Equiv.subtypeEquivRight fun x => by
      change f x = f p ↔ c * (f x).re = c * (f p).re ∧ c * (f x).im = c * (f p).im
      rw [mul_right_inj' hc'.ne',mul_right_inj' hc'.ne']
      exact Complex.ext_iff
  let E := (b.prodCongr (Equiv.refl ℂ)).trans e
  let B : X → ℂ := fun x => (c : ℂ) * (f x - f p)
  have hB (x : {x : X // f x = f p}) (z : ℂ) : B (E (x,z)) = z := by
    obtain ⟨h₁,h₂⟩ := hcoord (b x) z
    change (c : ℂ) * (f (e (b x,z)) - f p) = z
    apply Complex.ext <;>
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.sub_re,Complex.sub_im,zero_mul,add_zero,sub_zero,mul_sub] <;>
      linarith only [h₁,h₂]
  have hA (x : {x : X // f x = f p}) (z : ℂ) : E (x,z) = U.action V x.val z :=
    hflow (b x) z
  refine ⟨c,hc',E,fun x => he (b x),hB,fun x y z w => hdist (b x) (b y) z w,?_,?_⟩
  · intro x
    simp_rw [hA]
    exact U.holomorphic_orbit V K ha hJ x.val
  · intro hi
    have hhol := U.holomorphic_action V K ha hi hJ
    refine ⟨fun p => U.action V p.1 p.2, fun x z => (hA x z).symm, hhol, ?_⟩
    have hB' : MDifferentiable Iₙ Iℂ B :=
      mdifferentiable_const.mul (hf.1.sub mdifferentiable_const)
    have hproj : (fun x => ((E.symm x).1.val, (E.symm x).2)) =
        (fun x => (U.action V x (-B x), B x)) := by
      funext x
      obtain ⟨⟨y,z⟩,rfl⟩ := E.surjective x
      rw [E.symm_apply_apply, hB, hA, U.action_add, neg_add_cancel, U.action_zero]
    rw [hproj]
    exact (hhol.comp (mdifferentiable_id.prodMk hB'.neg)).prodMk hB'


end KahlerRigidity.Liu.ParallelComplexStructure
