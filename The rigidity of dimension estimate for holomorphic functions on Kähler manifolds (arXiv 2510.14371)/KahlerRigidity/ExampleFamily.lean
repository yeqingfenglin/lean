import KahlerRigidity.ExampleFamilyRotation
import KahlerRigidity.Radial
import Mathlib.Order.Interval.Set.Infinite

/-!
# Infinitely many sharp metrics on a fixed complex space

The first coordinate has squared length 2^(λ-1) at its unit point.
It distinguishes all parameters without a change of atlas or of
underlying manifold. Each metric in the open interval from Section 5
realizes the second dimension at the prescribed growth order.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open PoincareMT Filter
open scoped Manifold Bundle Topology ContDiff ENNReal

namespace KahlerRigidity.ExampleMetric.ProductGeometry

variable {n d : ℕ} {σ : Type*} [Fintype σ]
    (e : RealModel n ≃L[ℝ] (Option σ → ℂ)) (lam : ℝ)

theorem unit_point_value :
    (metric e lam).inner (firstLine e 1) (firstLine e 1) (firstLine e 1) =
      (2 : ℝ) ^ (lam - 1) := by
  rw [inner_firstLine,firstLine_none,pairing_self,norm_one,one_pow,mul_one]
  norm_num [factor,coefficient]

/-- Different parameters give different Riemannian tensors in the fixed chart. -/
theorem metric_injective : Function.Injective (metric e) := by
  intro a b h
  have hh := unit_point_value e a
  rw [h,unit_point_value] at hh
  exact (sub_left_inj.mp ((Real.strictMono_rpow_of_base_gt_one
    (show (1 : ℝ) < 2 by norm_num)).injective hh)).symm

/-- The asymptotic of the distance in the actual Riemannian metric
on the first complex line. -/
theorem intrinsic_radial_asymptotic (hl : 0 < lam) (hu : lam < 1)
    {ι : Type*} {L : Filter ι} {z : ι → ℂ} (hz : Tendsto (fun i => ‖z i‖) L atTop) :
    Tendsto (fun i => ((metric e lam).edist 0 (firstLine e (z i))).toReal / (‖z i‖ ^ lam))
      L (𝓝 (1/lam)) := by
  have h (w : ℂ) : splitCoordinates e (firstLine e w) = (w,0) := by
    change (e (firstLine e w) none,WithLp.toLp 2 (fun j => e (firstLine e w) (some j))) = _
    simp only [firstLine_none,firstLine_some]
    rfl
  simp_rw [edist_eq_pathDist,map_zero,h,ENNReal.toReal_ofReal (pathDist_nonneg ..)]
  exact radial_asymptotic hl hu hz

theorem infinite_parameter_image (hd : 1 ≤ d) :
    (metric e '' Set.Ioo (((d : ℝ)-1)/d) 1).Infinite := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h : ((d : ℝ)-1)/d < 1 := by rw [div_lt_iff₀ hd']; linarith
  exact (Set.Ioo_infinite h).image (metric_injective e).injOn

/-- The assertion in Section 1.1. The family lies on one fixed
complex manifold. Each metric is complete and has dimension N₂
at order d. The dimension holds simultaneously at every basepoint. -/
theorem infinitely_many_sharp_metrics (σ : Type*) [Fintype σ] (hd : 1 ≤ d) :
    let r := 2 * (Fintype.card σ + 1)
    let c := coordinates σ
    letI := complexAtlas c
    Set.Infinite {g : RiemannianMetric r (RealModel r) |
      letI := g.toMetricSpace
      ∃ (D : LeviCivitaData g) (K : Liu.ParallelComplexStructure D),
        K.AtlasCompatible (Fintype.card σ + 1) ∧ MetricComplete g ∧
        K.NonnegativeBisectional ∧ BiholomorphicToSpace (Fintype.card σ + 1) (RealModel r) ∧
        ∀ p : RealModel r,
          Module.finrank ℂ (O (Fintype.card σ + 1) p d) = N₂ (Fintype.card σ + 1) d ∧
          ¬FlatAt (Fintype.card σ + 1) p} := by
  refine (infinite_parameter_image (coordinates σ) hd).mono ?_
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨_,_,_,hK,hc,_,hb,_,_,hhol,hsharp⟩ := proposition_5_1 a σ hd ha.1 ha.2
  exact ⟨connection (coordinates σ) a,complexStructure (coordinates σ) a _,
    hK,hc,hb,hhol,hsharp⟩

end KahlerRigidity.ExampleMetric.ProductGeometry
