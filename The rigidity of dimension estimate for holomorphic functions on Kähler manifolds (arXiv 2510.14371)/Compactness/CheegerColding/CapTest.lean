import CheegerColding.RadialCap
import CheegerColding.HarmonicHeightTest

/-!
# Sharp weak comparison for the squared distance

Testing the radial Jacobian on each minimizing interval includes the
cut contribution with the correct sign. The cap bounds the test from
above. The comparison term is continuous even at radius zero.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory PoincareMT
open scoped Manifold ContDiff Topology Bundle

namespace CheegerColding

open Metric

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X}

variable {o : X} {F : X → ℝ} {C R S k : ℝ}

def squaredFlux (D : LeviCivitaData g) (o : X) (F : X → ℝ) (x : X) :=
  ((m:ℝ)+1)*F x + dist o x * radialPair D o F x

def capError (n : ℕ) (k S r : ℝ) :=
  capDivergence n S r + ((n-1:ℕ):ℝ)*k*S*radialCap S r

theorem capError_zero (n : ℕ) (k : ℝ) {S r : ℝ} (hr : S ≤ r) : capError n k S r = 0 := by
  rw [capError,capDivergence_of_ge hr,radialCap_of_ge hr,mul_zero,add_zero]

theorem capError_continuous (n : ℕ) (k S : ℝ) : Continuous (capError n k S) :=
  (capDivergence_continuous n S).add (continuous_const.mul (radialCap_C1 S).continuous)

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem cap_rayTest (D : LeviCivitaData g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) (hk : 0 ≤ k)
    (hF : ContMDiff (𝓡 (m+1)) 𝓘(ℝ, ℝ) ∞ F)
    (hb : ∀ x, 0 ≤ F x ∧ F x ≤ C * radialCap S (dist o x)) :
    RayTestMajorant D o k (fun x => C * capError (m+1) k S (dist o x) - squaredFlux D o F x) := by
  intro r γ W hW hd' hjet
  obtain ⟨u,hu,he,hu'⟩ := hjet F hF
  let b := fun t => C * radialCap S t - u t
  have hs : ContDiff ℝ 1 b :=
    (contDiff_const.mul (radialCap_C1 S)).sub (hu.of_le (by simp))
  refine ⟨fun t => t * b t,fun t => (m:ℝ)*b t + m*k*S*(C * radialCap S t),
    contDiff_id.mul hs,?_,?_,?_⟩
  · exact (continuous_const.mul hs.continuous).add
      (continuous_const.mul (continuous_const.mul (radialCap_C1 S).continuous))
  · intro t ht hγ
    have h := hb (γ t)
    rw [hd,hγ,← he t ht] at h
    have hb' : 0 ≤ b t := sub_nonneg.mpr h.2
    refine ⟨mul_nonneg ht.1.le hb',?_⟩
    have ht' := ht.1
    have hh : t * b t ≤ S * (C * radialCap S t) := by
      rcases le_total t S with hl|hl
      · exact mul_le_mul hl (sub_le_self _ h.1) hb' (ht'.le.trans hl)
      · rw [radialCap_of_ge hl,mul_zero,mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos ht'.le (by
          unfold b
          rw [radialCap_of_ge hl,mul_zero]
          exact sub_nonpos.mpr h.1)
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ)*k by positivity)
    dsimp only
    calc
      _ = (m:ℝ) * b t + m*k*(t*b t) := by field_simp
      _ ≤ _ := by linarith only [hmul]
  · intro t ht
    have hb' := ((radialCap_derivative S t).const_mul C).sub (hu' t ht)
    have hprod := (hasDerivAt_id' t).mul hb'
    change HasDerivAt (fun s => s*b s) _ t at hprod
    dsimp only [squaredFlux,capError,capDivergence]
    rw [hprod.deriv,hd,hd' t ht,← he t (hW ht)]
    simp only [b,Pi.sub_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring

end CheegerColding
