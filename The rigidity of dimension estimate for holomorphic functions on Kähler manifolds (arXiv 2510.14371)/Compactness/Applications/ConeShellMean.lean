import Applications.ConeShellSlope
import CheegerColding.BlowDownGrowth
import KahlerRigidity.JetMean

/-!
# An interior mean inequality for local holomorphic functions

A uniform lower volume estimate gives the same mean constant at all
centers and radii. The functions need only be holomorphic on the open
ball of integration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m k : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))



variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

open KahlerRigidity UniformWeight RiemannianMetric

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem cone_volume_bounds (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (∀ (x : X) (r : ℝ), 0 < r →
      a * r^(2*n) ≤ g.volumeMeasure.real (ball x r)) ∧ ∀ (x : X) (r : ℝ), 0 < r →
      g.volumeMeasure.real (ball x r) ≤ b * r^(2*n) := by
  let M : RicciModel m 0 X :=
    { g := g
      D := D
      complete := hc
      intrinsic := hd
      nonneg := le_rfl
      ricci := fun x v => by simpa using K.ricci_nonneg hb x v }
  let p : X := Classical.choice (inferInstance : Nonempty X)
  refine ⟨BlowDown.asymptoticRatio M p,euclideanUnitBallVolume (m+1),
    (BlowDown.maximalVolumeGrowth_iff M p hdim).mp hvol,euclideanUnitBallVolume_pos _,?_,?_⟩
  · intro x r hr
    rw [← hdim]
    exact BlowDown.volume_lower M p x hr
  · intro x r hr
    rw [← hdim]
    exact (div_le_iff₀ (pow_pos hr _)).mp (BlowDown.ratio_le_euclidean M x hr)

theorem local_shell_mean (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : X) (R : ℝ), 0 < R →
      ∀ f : X → ℂ, MDifferentiableOn Iₙ Iℂ f (ball q R) →
      IntegrableOn (fun x => ‖f x‖^2) (ball q R) g.volumeMeasure →
      ∀ x, dist q x ≤ 5*R/6 →
        R^(2*n)*‖f x‖^2 ≤ C * ∫ y in ball q R, ‖f y‖^2 ∂g.volumeMeasure := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨a,_,ha',_,hlo,_⟩ := cone_volume_bounds K hdim hc hd hb hvol
  obtain ⟨B,hB,h⟩ := mean_bound_on (ChengYau.realConstant_pos m) (by omega : 0<n) ha' hlo
  refine ⟨12^(2*n)*(B+B),by positivity,fun q R hR f hf hi x hx => ?_⟩
  obtain ⟨u,v,hu,hv,he⟩ := extend_parts K ha (show 11*R/12 < R by linarith) hf
  have hz (z : X) (h : dist x z ≤ R/12) : dist q z ≤ 11*R/12 := by
    linarith [dist_triangle q x z]
  have hsub : ball x (R/12) ⊆ ball q R := ball_subset_ball' (by rw [dist_comm]; linarith)
  let I := ∫ y in ball q R, ‖f y‖^2 ∂g.volumeMeasure
  have part (w : X → ℝ) (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w)
      (hΔ : ∀ z, dist q z ≤ 11*R/12 → D.laplacian w z = 0)
      (hbound : ∀ z, dist q z ≤ 11*R/12 → |w z| ≤ ‖f z‖) :
      (R/12)^(2*n)*(w x)^2 ≤ B*I := by
    have hp := h (fun z => (w z : ℂ)) (Complex.continuous_ofReal.comp hw.continuous)
      x (R/12) (by positivity)
      (interior_harmonic D hm hc hd (K.ricci_nonneg hb) hw (fun z h => hΔ z (hz z h.le)))
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    refine (setIntegral_mono_on (integral_on_ball (hw.continuous.pow 2) _ _)
      (hi.mono_set hsub) measurableSet_ball ?_).trans
        (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun _ hy => hsub hy))
    intro z hy
    change (w z)^2 ≤ _
    rw [← sq_abs (w z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound z (hz z
      (by rw [dist_comm]; exact (mem_ball.mp hy).le))) 2
  have hu' := part u hu (fun z h => (he z h).2.2.1) (fun z h => by
    rw [(he z h).1]
    exact Complex.abs_re_le_norm _)
  have hv' := part v hv (fun z h => (he z h).2.2.2) (fun z h => by
    rw [(he z h).2.1]
    exact Complex.abs_im_le_norm _)
  have hn : ‖f x‖^2 = (u x)^2 + (v x)^2 := by
    have hx' := he x (by linarith)
    rw [hx'.1,hx'.2.1,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
  rw [hn]
  calc
    _ = 12^(2*n) * ((R/12)^(2*n) * (u x)^2 + (R/12)^(2*n) * (v x)^2) := by
      rw [← mul_add,← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (12:ℝ) ≠ 0)]
    _ ≤ _ := by
      rw [mul_assoc,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hu' hv') (by positivity)

end CheegerColding.ConePotential
