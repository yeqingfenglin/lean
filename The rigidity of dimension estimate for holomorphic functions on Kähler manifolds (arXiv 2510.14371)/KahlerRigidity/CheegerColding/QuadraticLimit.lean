import KahlerRigidity.CheegerColding.Contact

/-!
# Euclidean quadratic upper tests by opposite distance barriers

The two distance profiles associated to a unit vector have opposite
linear limits. Adding the same positive slope to both profiles therefore
leaves the limiting test unchanged. On the source, both profiles are
increasing near the lifted contact points.
-/

noncomputable section
set_option autoImplicit false
namespace KahlerRigidity.CheegerColding
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace

variable {m k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- A strict quadratic contact must have nonnegative Euclidean trace. -/
def QuadraticComparison (F : E → ℝ) : Prop :=
  ∀ (x : E) (r : ℝ), 0 < r → ∀ (l : ℕ) (v : Fin l → E) (c b : Fin l → ℝ),
    (∀ j, ‖v j‖ = 1) →
    (∀ z ∈ closedBall x r, z ≠ x →
      F z - F x < ∑ j, (c j * ⟪v j, z-x⟫^2 + b j * ⟪v j, z-x⟫)) →
    0 ≤ ∑ j, 2*c j

private theorem aux_tendsto {f g e : ℕ → ℝ} {z : ℝ}
    (hg : Tendsto g atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ i, |f i - g i| ≤ e i) : Tendsto f atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hδ)),
    hg.eventually (ball_mem_nhds _ (half_pos hδ))] with i hi hj
  have hh : dist (f i) (g i) < δ/2 := by rw [Real.dist_eq]; exact (h i).trans_lt hi
  exact (dist_triangle _ (g i) _).trans_lt
    ((add_lt_add hh (mem_ball.mp hj)).trans_eq (add_halves _))

private theorem far_pole (x v : E) (hv : ‖v‖ = 1) {w : ℕ → E}
    {z : E} (hw : Tendsto w atTop (𝓝 z))
    {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) (ha : ∀ i, 0 < A i) :
    Tendsto (fun i => dist (w i) (x - A i • v) - A i) atTop (𝓝 ⟪v,z-x⟫) := by
  let u := fun i => w i - x
  let q := fun i => dist (w i) (x - A i • v) - A i
  have hu : Tendsto u atTop (𝓝 (z-x)) := hw.sub_const x
  have he (i) : |q i - ⟪v,u i⟫| ≤ ‖u i‖^2 / A i := by
    have hn : ‖A i • v‖ = A i := by simp [norm_smul,abs_of_pos (ha i),hv]
    have hv' : dist x (x - A i • v) = A i := by simpa [dist_eq_norm] using hn
    have hb : |q i| ≤ ‖u i‖ := by
      have ht := abs_dist_sub_le (w i) x (x - A i • v)
      rwa [hv',dist_eq_norm (w i) x] at ht
    have hq : q i + A i = ‖A i • v + u i‖ := by
      unfold q u
      rw [sub_add_cancel,dist_eq_norm,show w i - (x - A i • v) = A i • v + (w i - x) by abel]
    have hs := congrArg (fun a : ℝ => a^2) hq
    rw [norm_add_sq_real, hn,real_inner_smul_left] at hs
    have hq₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hq₂
    rw [le_div_iff₀ (ha i)]
    conv_lhs => rhs; rw [← abs_of_pos (ha i)]
    rw [← abs_mul,abs_le]
    constructor <;> nlinarith only [hs,hq₂,sq_nonneg (q i),sq_nonneg ‖u i‖]
  have hb := (hu.norm.pow 2).div_atTop hA
  have hi : Tendsto (fun i => ⟪v, u i⟫) atTop (𝓝 ⟪v,z-x⟫) :=
    tendsto_const_nhds.inner hu
  exact aux_tendsto hi hb he

namespace BlowDown

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ProperSpace X]
  {B : BlowDown X (0 : EuclideanSpace ℝ (Fin k))} {φ : ℕ → ℕ}
  {u : ℕ → X → ℝ} {F : EuclideanSpace ℝ (Fin k) → ℝ}

private theorem positive_slopes {ι : Type} [Fintype ι] (hφ : StrictMono φ)
    (hu : ∀ i, Continuous (u i)) (hc : ∀ i, DistanceComparison m (u i))
    (hp : B.Projected φ u F) (hF : Continuous F) (x : E) (hx :
      Tendsto (fun i => u i (B.sample (φ i) x)) atTop (𝓝 (F x)))
    {R : ℝ} (hR : 0 < R) (v : ι → E) (hv : ∀ j, ‖v j‖ = 1)
    (c b : ι → ℝ) (hb : ∀ j, 0 < b j)
    (ht : ∀ z ∈ closedBall x R, z ≠ x →
      F z - F x < ∑ j, (c j * ⟪v j, z-x⟫^2 + b j * ⟪v j, z-x⟫)) :
    0 ≤ ∑ j, 2*c j := by
  let A := fun i : ℕ => (i : ℝ)+1
  let ε := fun i => 1/A i
  have ha (i) : 0 < A i := by unfold A; positivity
  have he (i) : 0 < ε i := one_div_pos.mpr (ha _)
  have hA : Tendsto A atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z q w hz hq hw hbound htrace using
    fun i => contact hφ hu hc hp x hx hR (ha i) (he i) v hv c b
  have hcompact (i) : z i ∈ closedBall x (R+1) := mem_closedBall.mpr ((hz i).trans
    (add_le_add le_rfl (div_le_self zero_le_one (by unfold A; simp))))
  obtain ⟨y,_,σ,hσ,hy⟩ := (isCompact_closedBall x (R+1)).tendsto_subseq hcompact
  have hs := hσ.tendsto_atTop
  have hδ := hε.comp hs
  have hlim (j : ι) : Tendsto (fun i => q (σ i) j) atTop (𝓝 ⟪v j,y-x⟫) := by
    have hf := far_pole x (v j) (hv j) hy (hA.comp hs) (fun i => ha (σ i))
    exact aux_tendsto hf hδ (fun i => hq (σ i) j)
  have hzero (j : ι) : Tendsto (fun i => w (σ i) j) atTop (𝓝 0) := by
    exact aux_tendsto tendsto_const_nhds hδ (fun i => by rw [sub_zero]; exact hw (σ i) j)
  have hsum (t : ℕ → ι → ℝ) (l : ι → ℝ)
      (h : ∀ j, Tendsto (fun i => t (σ i) j) atTop (𝓝 (l j))) :
      Tendsto (fun i => ∑ j, (c j * t (σ i) j ^ 2 + b j * t (σ i) j))
        atTop (𝓝 (∑ j, (c j * l j ^ 2 + b j * l j))) :=
    tendsto_finsetSum _ fun j _ => (((h j).pow 2).const_mul _).add ((h j).const_mul _)
  have hy' : y ∈ closedBall x R := by
    have hlt := le_of_tendsto_of_tendsto (hy.dist (tendsto_const_nhds (x := x)))
      (hδ.const_add R) (Eventually.of_forall fun i => hz (σ i))
    simpa only [mem_closedBall,add_zero] using hlt
  have hyx : y = x := by
    have hcmp := le_of_tendsto_of_tendsto
      ((hsum w _ hzero).const_sub (F x))
      (((hF.continuousAt.tendsto.comp hy).sub (hsum q _ hlim)).add (hδ.const_mul 2))
      (Eventually.of_forall fun i => hbound (σ i))
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,
      Finset.sum_const_zero,sub_zero] at hcmp
    by_contra hn
    have hlt := ht y hy' hn
    linarith
  subst y
  simp only [sub_self,inner_zero_right] at hlim
  have hnear : ∀ᶠ i in atTop, dist (z (σ i)) x + ε (σ i) < R := by
    have hu' := (hy.dist (tendsto_const_nhds (x := x))).add hδ
    rw [dist_self,zero_add] at hu'
    exact hu'.eventually (gt_mem_nhds hR)
  have hfar (j : ι) : ∀ᶠ i in atTop, A (σ i)/2 ≤ q (σ i) j + A (σ i) := by
    filter_upwards [(hlim j).eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
      (hA.comp hs).eventually (eventually_ge_atTop 2)] with i hi hi'
    change 2 ≤ A (σ i) at hi'
    linarith
  have hder (j : ι) : Tendsto (fun i => 2*c j*q (σ i) j + b j) atTop (𝓝 (b j)) := by
    simpa only [mul_zero,zero_add] using ((hlim j).const_mul (2*c j)).add_const (b j)
  have htr : Tendsto (fun i => ∑ j, (2*c j + (2*c j*q (σ i) j + b j) *
      (4*(m:ℝ)/A (σ i)))) atTop (𝓝 (∑ j, 2*c j)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    simpa only [Function.comp_apply,mul_zero,add_zero] using ((hder j).mul
      ((tendsto_const_nhds (x := 4*(m:ℝ))).div_atTop (hA.comp hs))).const_add (2*c j)
  refine ge_of_tendsto htr ?_
  filter_upwards [hnear,eventually_all.mpr hfar,
    eventually_all.mpr (fun j => (hder j).eventually (lt_mem_nhds (hb j)))] with i hi hj hk
  exact htrace (σ i) hi hj hk

theorem quadratic_comparison (hφ : StrictMono φ)
    (hu : ∀ i, Continuous (u i)) (hc : ∀ i, DistanceComparison m (u i))
    (hp : B.Projected φ u F) (hF : Continuous F)
    (hx : ∀ x, Tendsto (fun i => u i (B.sample (φ i) x)) atTop (𝓝 (F x))) :
    QuadraticComparison F := by
  intro x R hR l v c b hv ht
  let w := Sum.elim v (fun i => -v i)
  let a := Sum.elim c (fun _ : Fin l => (0:ℝ))
  let d := Sum.elim (fun j => b j + (|b j| + 1)) (fun j => |b j| + 1)
  have hw : ∀ j, ‖w j‖ = 1 := by rintro (j|j) <;> simp [w,hv]
  have hd : ∀ j, 0 < d j := by
    rintro (j|j)
    · simp only [d,Sum.elim_inl]
      linarith [neg_le_abs (b j)]
    · simp only [d,Sum.elim_inr]; positivity
  have bound := positive_slopes hφ hu hc hp hF x (hx x) hR w hw a d hd (by
    intro z hz hne
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
    refine (ht z hz hne).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    simp only [a,d,w,Sum.elim_inl,Sum.elim_inr,inner_neg_left]
    ring)
  simpa [a,Fintype.sum_sum_type] using bound

end BlowDown
end KahlerRigidity.CheegerColding
