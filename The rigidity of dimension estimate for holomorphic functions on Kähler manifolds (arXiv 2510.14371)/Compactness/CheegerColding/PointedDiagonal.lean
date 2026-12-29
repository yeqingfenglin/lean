import CheegerColding.Rescaling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Changing basepoint, scale and taking diagonal pointed limits

The diagonal approximation uses one sampling map for each new source.
It needs control on expanding balls only for the inner approximation.
No properness or geodesic assumption is used.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped Topology

namespace CheegerColding.PointedLimit

variable {Y : Type*} [MetricSpace Y] {o : Y}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  (L : PointedLimit o X p)

/-- A sample of a new center gives exact basepoint preservation. -/
def recenter (z : Y) : PointedLimit z X (fun i => L.sample i z) where
  sample := L.sample
  base := fun _ => rfl
  distortion R hR ε hε := by
    have hs : 0 < R + dist z o := add_pos_of_pos_of_nonneg hR dist_nonneg
    have hin {x : Y} (hx : x ∈ closedBall z R) : x ∈ closedBall o (R + dist z o) :=
      mem_closedBall.mpr ((dist_triangle x z o).trans (add_le_add_left (mem_closedBall.mp hx) _))
    filter_upwards [L.distortion _ hs ε hε] with i hi
    exact fun x hx y hy => hi x (hin hx) y (hin hy)
  dense R hR ε hε := by
    let S := R + dist z o + 1
    let e := min (ε/2) 1
    have he : 0 < e := lt_min (half_pos hε) zero_lt_one
    have hS : 0 < S := by unfold S; positivity
    have hz : z ∈ closedBall o (S+e) := mem_closedBall.mpr (by unfold S; linarith)
    filter_upwards [L.dense S hS e he,L.distortion (S+e) (by positivity) e he] with i hi hd
    intro w hw
    have hzo := hd z hz o (mem_closedBall_self (by positivity))
    rw [L.base] at hzo
    have hw' : w ∈ closedBall (p i) S := by
      apply mem_closedBall.mpr
      unfold S
      linarith only [dist_triangle w (L.sample i z) (p i),mem_closedBall.mp hw,
        (abs_le.mp hzo).2,show e ≤ 1 from min_le_right _ _]
    obtain ⟨x,hx,hxw⟩ := hi w hw'
    have he' : e ≤ ε/2 := min_le_left _ _
    refine ⟨x, mem_closedBall.mpr ?_,hxw.trans (by linarith)⟩
    linarith only [(abs_le.mp (hd x hx z hz)).1,dist_triangle (L.sample i x) w (L.sample i z),
      hxw,mem_closedBall.mp hw,he']

/-- A pointed approximation can be transported by any sequence of
bijective rescalings with a common scale. -/
def scaleEquiv (L : PointedLimit o X p) (r : Ioi (0:ℝ)) {Z : ℕ → Type*} [∀ i, MetricSpace (Z i)]
    (e : ∀ i, X i ≃ Z i) (he : ∀ i x y, dist (e i x) (e i y) = dist x y / r.val) :
    PointedLimit (⟨o⟩ : Rescaling Y r) Z (fun i => e i (p i)) where
  sample i y := e i (L.sample i y.val)
  base i := congrArg (e i) (L.base i)
  distortion R hR ε hε := by
    have hr : 0 < r.val := r.property
    have hin {x : Rescaling Y r} (hx : x ∈ closedBall ⟨o⟩ R) :
        x.val ∈ closedBall o (R*r.val) :=
      mem_closedBall.mpr ((div_le_iff₀ hr).mp (mem_closedBall.mp hx))
    filter_upwards [L.distortion (R*r.val) (by positivity) (ε*r.val) (by positivity)] with i hi
    intro x hx y hy
    rw [he,Rescaling.dist_eq,← sub_div,abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (hi _ (hin hx) _ (hin hy))
  dense R hR ε hε := by
    have hr : 0 < r.val := r.property
    filter_upwards [L.dense (R*r.val) (by positivity) (ε*r.val) (by positivity)] with i hi
    intro w hw
    obtain ⟨v,rfl⟩ := (e i).surjective w
    rw [mem_closedBall,he,div_le_iff₀ hr] at hw
    obtain ⟨z,hz,hzv⟩ := hi v (mem_closedBall.mpr hw)
    refine ⟨⟨z⟩, mem_closedBall.mpr ((div_le_iff₀ hr).mpr ?_),?_⟩
    · rw [add_mul]
      exact mem_closedBall.mp hz
    · rw [he]
      exact (div_le_iff₀ hr).mpr hzv

/-- The additional eventually true condition allows one to preserve
independent approximation requirements along the same diagonal. -/
theorem diagonal_with_sample (L : PointedLimit o X p)
    {Z : ℕ → ℕ → Type*} [∀ i j, MetricSpace (Z i j)] {q : ∀ i j, Z i j}
    (A : ∀ i, PointedLimit (p i) (Z i) (q i))
    {P : ℕ → ℕ → Prop} (hP : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ n : ℕ → ℕ, (∀ i, P i (n i)) ∧
      ∃ P : PointedLimit o (fun i => Z i (n i)) (fun i => q i (n i)),
        ∀ i y, P.sample i y = (A i).sample (n i) (L.sample i y) := by
  let S (i : ℕ) := (i : ℝ) + 1
  let e (i : ℕ) := 1 / S i
  have hS (i : ℕ) : 0 < S i := by unfold S; positivity
  have he (i : ℕ) : 0 < e i := one_div_pos.mpr (hS i)
  have hs : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun i => (lt_add_one (i : ℝ)).le) tendsto_natCast_atTop_atTop
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n hn hd hr using fun i => ((hP i).and
    (((A i).distortion (S i+e i) (add_pos (hS i) (he i)) (e i) (he i)).and
     ((A i).dense (S i) (hS i) (e i) (he i)))).exists
  let f i (y : Y) := (A i).sample (n i) (L.sample i y)
  refine ⟨n,hn,⟨f,fun i => by unfold f; rw [L.base,(A i).base],?_,?_⟩,fun _ _ => rfl⟩
  · intro R hR ε hε
    filter_upwards [L.distortion R hR (ε/2) (half_pos hε),
      hs.eventually (eventually_ge_atTop (R+ε)),ht.eventually (gt_mem_nhds (half_pos hε))]
      with i hi hiS hie
    have hmem {x : Y} (hx : x ∈ closedBall o R) : L.sample i x ∈ closedBall (p i) (S i+e i) := by
      have hxo := hi x hx o (mem_closedBall_self hR.le)
      rw [L.base] at hxo
      exact mem_closedBall.mpr (by linarith only [(abs_le.mp hxo).2,mem_closedBall.mp hx,hiS,hε,he i])
    intro x hx y hy
    exact (abs_sub_le _ (dist (L.sample i x) (L.sample i y)) _).trans
      ((add_le_add (hd i _ (hmem hx) _ (hmem hy)) (hi x hx y hy)).trans (by linarith))
  · intro R hR ε hε
    filter_upwards [L.dense (R+ε/2) (by positivity) (ε/2) (half_pos hε),
      L.distortion (R+ε) (by positivity) (ε/2) (half_pos hε),
      hs.eventually (eventually_ge_atTop (R+2*ε)),ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
      with i hi hi' hiS hie
    intro z hz
    have hRS : R ≤ S i := by linarith
    obtain ⟨w,hwS,hwz⟩ := hr i z (closedBall_subset_closedBall hRS hz)
    have hwo := hd i w hwS (p i) (mem_closedBall_self (add_pos (hS i) (he i)).le)
    rw [(A i).base] at hwo
    have hw : w ∈ closedBall (p i) (R+ε/2) := mem_closedBall.mpr (by
      linarith only [dist_triangle ((A i).sample (n i) w) z (q i (n i)),mem_closedBall.mp hz,
        (abs_le.mp hwo).1,hwz,hie])
    obtain ⟨x,hx,hxw⟩ := hi w hw
    rw [show R+ε/2+ε/2 = R+ε by ring] at hx
    have hxo := hi' x hx o (mem_closedBall_self (by positivity))
    rw [L.base] at hxo
    have hxS : L.sample i x ∈ closedBall (p i) (S i+e i) :=
      mem_closedBall.mpr (by linarith only [(abs_le.mp hxo).2,mem_closedBall.mp hx,hiS,hε,he i])
    refine ⟨x,hx,?_⟩
    exact (dist_triangle _ ((A i).sample (n i) w) _).trans
      (by unfold f; linarith only [(abs_le.mp (hd i _ hxS w hwS)).2,hxw,hwz,hie])

theorem diagonal (L : PointedLimit o X p)
    {Z : ℕ → ℕ → Type*} [∀ i j, MetricSpace (Z i j)] {q : ∀ i j, Z i j}
    (A : ∀ i, PointedLimit (p i) (Z i) (q i))
    {P : ℕ → ℕ → Prop} (hP : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ n : ℕ → ℕ, (∀ i, P i (n i)) ∧
      Nonempty (PointedLimit o (fun i => Z i (n i)) (fun i => q i (n i))) := by
  obtain ⟨n,hn,P,_⟩ := L.diagonal_with_sample A hP
  exact ⟨n,hn,⟨P⟩⟩

end CheegerColding.PointedLimit
