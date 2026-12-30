import KahlerRigidity.ExtremalSplitDisk
import KahlerRigidity.LiuCoordinates

/-!
# Negative Euler degree forces vanishing

The potential has compact sublevels by Gaussian decay. Multiplication
by the distance to the top level puts the maximum in the interior,
where a radial parallel test tuple contradicts negative homogeneity.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Filter
open scoped Topology ContDiff

namespace KahlerRigidity.ExtremalSplit

open PoincareMT PoincareMT.LeviCivitaData MeasureTheory
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
  {g : RiemannianMetric m X} {D : LeviCivitaData g}

local notation "IR" => (𝓡 m)
local notation "R" => 𝓘(ℝ, ℝ)
local notation "TX" => TangentSpace (𝓡 m)


open Liu Liu.ParallelComplexStructure

set_option quotPrecheck false
local notation "TM" => (y : X) → TangentSpace (𝓡 m) y


variable {k : ℕ} {x : X} {T : CovariantTensorEvaluation m X k}

theorem weighted_tensor (hT : IsSmoothCovariantTensor T)
    {u : X → ℝ} (hu : ContMDiff IR R ∞ u) :
    IsSmoothCovariantTensor (fun y v => u y * T y v) := by
  constructor
  · intro y
    obtain ⟨A,hA⟩ := hT.1 y
    refine ⟨u y • A,fun v => ?_⟩
    change u y * T y v = u y * A v
    rw [hA]
  · intro s hs V hV
    exact hu.contMDiffOn.mul (hT.2 s hs V hV)

theorem square_local_max {u : X → ℝ} (hu : SmoothGerm m u x)
    (hm : IsLocalMax (fun y => u y ^ 2) x) (hx : u x ≠ 0) :
    mvfderiv IR u x = 0 := by
  obtain ⟨F,hF,h⟩ := hu.extend
  have hmax : IsLocalMax (fun y => F y * F y) x := by
    filter_upwards [h,hm] with y hy hle
    rw [hy,h.self_of_nhds,←pow_two,←pow_two]
    exact hle
  have hF' : ContMDiff IR R ∞ (fun y => F y * F y) := hF.mul hF
  have he := mvfderiv_eq_zero_of_isLocalMax hF' hmax
  have hd := (hF x).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_mul hd hd,←add_smul] at he
  rw [←Poincare.mvfderiv_eq_of_eventuallyEq h]
  exact (smul_eq_zero.mp he).resolve_left (by rw [h.self_of_nhds]; intro h'; exact hx (by linarith only [h']))

namespace Potential

variable (P : Potential D)

def Coercive : Prop := ∀ r : ℝ, IsCompact {y | P.φ y ≤ r}

theorem coercive [ConnectedSpace X] (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    {p : X} {M : ℝ} (hb : ∀ y, dist p y ^ 2 ≤ M - 192 * P.f (1,y)) :
    P.Coercive := by
  let : ProperSpace X := proper_of_complete hc hd
  intro r
  have hs := isClosed_le P.smooth_φ.continuous (continuous_const (y := r))
  apply (isCompact_closedBall p (Real.sqrt (M + 96*r))).of_isClosed_subset hs
  intro y hy
  change P.φ y ≤ r at hy
  unfold φ at hy
  rw [Metric.mem_closedBall,dist_comm]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt (by linarith only [hy,hb y]))

theorem negative_degree (hc : P.Coercive) (hT : IsSmoothCovariantTensor T)
    {d : ℝ} (hd : d < 0) (he : P.Homogeneous T d) (p : X) (u : Fin k → TX p) :
    T p u = 0 := by
  by_contra hne
  let r := P.φ p + 1
  let a := fun y => r - P.φ y
  let U := fun (y : X) (v : Fin k → TX y) => a y * T y v
  have ha : ContMDiff IR R ∞ a := contMDiff_const.sub P.smooth_φ
  have hU : IsSmoothCovariantTensor U := weighted_tensor hT ha
  have hp : P.φ p ≤ r := le_add_of_nonneg_right zero_le_one
  have hu : U p u ≠ 0 := mul_ne_zero (show a p ≠ 0 by simp [a,r]) hne
  obtain ⟨z,hz,huz⟩ := disk_nonzero g hU hu
  obtain ⟨_,⟨y,hy,v,hv,rfl⟩,hmax⟩ := (compact_evaluations g hU (hc r)).exists_isMaxOn
    ⟨_,p,hp,z,hz,rfl⟩ continuousOn_id
  have hval : U p z ^ 2 ≤ U y v ^ 2 := hmax ⟨p,hp,z,hz,rfl⟩
  have hpos := huz.trans_le hval
  have hu₀ : U y v ≠ 0 := by
    intro e
    rw [e] at hpos
    norm_num at hpos
  have hy' : 0 < a y := lt_of_le_of_ne (sub_nonneg.mpr hy)
    (fun e => hu₀ (by unfold U; rw [←e,zero_mul]))
  choose V hV hVs hV₀ _ hVn using fun i => radial_unit D (v i)
  have hVx : (fun i => V i y) = v := funext hV
  let S := fun w => T w (fun i => V i w)
  have hS : SmoothGerm m S y := by
    filter_upwards [eventually_all.mpr hVs] with w hw
    exact hT.contMDiffAt_apply (X := V) hw
  have ht : S y ≠ 0 := by
    unfold S
    rw [hVx]
    exact right_ne_zero_of_mul hu₀
  have hm : IsLocalMax (fun w => (a w * S w)^2) y := by
    filter_upwards [eventually_all.mpr hVn,ha.continuous.continuousAt.eventually
      (eventually_gt_nhds hy')] with w hw hw'
    have he' : ∀ i, g.inner w (V i w) (V i w) ≤ 1 :=
      fun i => (hw i).trans_le (hv i)
    have hsub : P.φ w ≤ r := (sub_pos.mp hw').le
    change U w (fun i => V i w)^2 ≤ U y (fun i => V i y)^2
    rw [hVx]
    exact hmax ⟨w,hsub,_,he',rfl⟩
  have hs : SmoothGerm m (fun w => a w * S w) y :=
    SmoothGerm.mul (Eventually.of_forall ha) hS
  have hg := square_local_max hs hm (mul_ne_zero hy'.ne' ht)
  have hder := DFunLike.congr_fun hg (P.W y)
  rw [mvfderiv_fun_mul ((ha y).mdifferentiableAt (by simp))
    ((Filter.Eventually.self_of_nhds hS).mdifferentiableAt (by simp)),add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,zero_apply] at hder
  have hdS : mvfderiv IR S y (P.W y) = d * S y :=
    (tensor_normal D hT V hVs hV₀ (P.W y)).symm.trans (he _ _)
  have hda : mvfderiv IR a y (P.W y) = -energy D P.φ y := by
    unfold a
    rw [mvfderiv_fun_sub mdifferentiableAt_const
      ((P.smooth_φ y).mdifferentiableAt (by simp)),mvfderiv_const,sub_apply,zero_apply,
      zero_sub,←D.inner_gradient]
    rfl
  rw [hdS,hda] at hder
  have hzero : (a y * d - energy D P.φ y) * S y = 0 := by linarith only [hder]
  have hneg : a y * d - energy D P.φ y < 0 :=
    sub_neg.mpr ((mul_neg_of_pos_of_neg hy' hd).trans_le (energy_nonneg D P.φ y))
  exact mul_ne_zero hneg.ne ht hzero

theorem parallel_top_jet (hc : P.Coercive) {u : X → ℝ} (hu : ContMDiff IR R ∞ u)
    (hn : ∀ x, P.Local (D.gradient u) x) {d : ℕ}
    (he : ∀ x, mvfderiv IR u x (P.W x) = d * u x) :
    D.covariantTensorDerivative (jet D u d) = 0 := by
  funext x v
  exact P.negative_degree hc (jet_smooth D hu (d+1))
    (by simp) (P.homogeneous_jet hu hn he (d+1)) x v

end Potential

end KahlerRigidity.ExtremalSplit
