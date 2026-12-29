import CheegerColding.TwoCosines
import CheegerColding.CosineLimit
import CheegerColding.ConeLaw

/-!
# From a volume cone to the radial cosine law

The center and the curvature scale are fixed by the sequence. The
volume normalization is arbitrary. Every interpolation point satisfies
the identity, including on limit segments through singular points.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

namespace CheegerColding

open PoincareMT

variable {m : ℕ} {k w : ℕ → ℝ} {c R r : ℝ}
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] {o : Y}

set_option maxHeartbeats 950000 in
theorem PointedLimit.radial_cosine (L : PointedLimit o X p) (hm : 0 < m)
    (M : ∀ i, RicciModel m (k i) (X i)) (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hv : ∀ u : ℝ, 0 < u → Tendsto (fun i => w i * (M i).volume.real (ball (p i) u))
      atTop (𝓝 (c*u^(m+1)))) : RadialCosineLaw o := by
  intro x b y s hs hs' h₁ h₂
  rcases hs.eq_or_lt with rfl|hs
  · rw [zero_mul,dist_eq_zero] at h₁
    subst b
    simp [coneChord,dist_comm y o]
  let R := 2*(dist x o+dist y o+dist b o+1)
  have hR : 1 ≤ R/2 := by
    unfold R
    linarith [dist_nonneg (x := x) (y := o),
      dist_nonneg (x := y) (y := o),dist_nonneg (x := b) (y := o)]
  have hball (z : Y) (hz : dist z o < R/2) :
      ∀ᶠ i in atTop, L.sample i z ∈ closedBall (p i) (R/2) := by
    filter_upwards [(L.dist_tendsto z o).eventually (gt_mem_nhds hz)] with i hi
    rw [L.base] at hi
    exact mem_closedBall.mpr hi.le
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he' (j) : 0 < e j := by unfold e; positivity
  have hx' := dist_nonneg (x := x) (y := o)
  have hy' := dist_nonneg (x := y) (y := o)
  have hb' := dist_nonneg (x := b) (y := o)
  let C := 2*(2*R)+5+(2*R)^4
  have haux (j : ℕ) : ∃ i : ℕ, j ≤ i ∧ ∃ z ∈ ball (L.sample i x) (e j),
      ∃ y' ∈ ball (L.sample i y) (e j), ∃ b' ∈ ball (L.sample i b) (e j), ∃ v,
        s*|dist y' v ^ 2 - coneChord s (dist (p i) z) (dist (p i) y') (dist y' z)| ≤ C*e j ∧
        s*|dist b' v ^ 2 - coneChord s (dist (p i) z) (dist (p i) b') (dist b' z)| ≤ C*e j := by
    have hej : e j ≤ R/2 := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (show (1:ℝ) ≤ j+1 by simp)).trans (by simpa using hR)
    obtain ⟨i,hj,hi,hx,hy,hb⟩ := ((eventually_ge_atTop j).and
      ((eventually_two_cosines hm M hk hw hc hv hs hs' (he' j) hej (he' j)).and
        ((hball x (by unfold R; linarith)).and
          ((hball y (by unfold R; linarith)).and (hball b (by unfold R; linarith)))))).exists
    obtain ⟨z,hz,y',hy',b',hb',v,_,_,ha,hb⟩ := hi _ _ _ hx hy hb
    exact ⟨i,hj,z,hz,y',hy',b',hb',v,ha,hb⟩
  choose φ hφ z hz u hu a ha v hv₁ hv₂ using haux
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hd (a b : Y) : Tendsto (fun j => dist (L.sample (φ j) a) (L.sample (φ j) b))
      atTop (𝓝 (dist a b)) := (L.dist_tendsto a b).comp ht
  have hnear (q : Y) (f : ∀ j, X (φ j))
      (hf : ∀ j, f j ∈ ball (L.sample (φ j) q) (e j)) :
      Tendsto (fun j => dist (f j) (L.sample (φ j) q)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => dist_nonneg) (fun j => (mem_ball.mp (hf j)).le)
  have hbase : Tendsto (fun j => dist (p (φ j)) (L.sample (φ j) o)) atTop (𝓝 0) := by
    simp [L.base]
  have hz' := hnear x z hz
  have hu' := hnear y u hu
  have ha' := hnear b a ha
  have hdx := tendsto_dist_perturb (hd o x) hbase hz'
  have hdy := tendsto_dist_perturb (hd o y) hbase hu'
  have hdb := tendsto_dist_perturb (hd o b) hbase ha'
  have hE := he.const_mul C
  rw [mul_zero] at hE
  have hzero := tendsto_coneChord (U := fun j => dist (a j) (v j) ^ 2)
    hs hdx hdb (tendsto_dist_perturb (hd b x) ha' hz') hE hv₂
  rw [h₁,h₂,coneChord_on_segment] at hzero
  have hva := tendsto_dist_zero_of_sq hzero
  have hvb : Tendsto (fun j => dist (v j) (a j)) atTop (𝓝 0) := by
    simpa only [dist_comm] using hva
  have hyb := tendsto_dist_perturb (tendsto_dist_perturb (hd y b) hu' ha')
    (u := u) (by simp) hvb
  exact tendsto_nhds_unique (hyb.pow 2)
    (tendsto_coneChord hs hdx hdy (tendsto_dist_perturb (hd y x) hu' hz') hE hv₁)

end CheegerColding