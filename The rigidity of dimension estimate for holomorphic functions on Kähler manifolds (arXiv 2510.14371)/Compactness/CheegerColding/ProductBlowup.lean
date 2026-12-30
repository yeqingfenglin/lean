import CheegerColding.BlowDownGeometry
import CheegerColding.TangentPacking
import CheegerColding.MetricExtraction
import CheegerColding.FullRank
import CheegerColding.WeightedSamples

/-!
# Blowups of split metric limits

Uniform nets on rescalings of the product project to nets on the
residual factor. Extract the pointed limit there. Translations and
dilations of the Euclidean factor then recover the full product limit
along precisely the same subsequence.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter Metric
open scoped Topology

namespace CheegerColding.BlowDown

namespace ProductBlowup

variable {k : ℕ} {Y Z : Type} [MetricSpace Y] [MetricSpace Z]

/-- Insert the Euclidean coordinate at the prescribed center and
scale, retaining the rescaled residual coordinate. -/
def insert (q : Model k Y) (r : Ioi (0:ℝ)) (u : Flat k) (y : Rescaling Y r) :
    Rescaling (Model k Y) r :=
  ⟨WithLp.toLp 2 (r.val • u + q.fst,y.val)⟩

omit [MetricSpace Y] in
theorem insert_base (q : Model k Y) (r : Ioi (0:ℝ)) :
    insert q r 0 ⟨q.snd⟩ = ⟨q⟩ := by
  rw [insert,smul_zero,zero_add]
  rfl

omit [MetricSpace Y] in
theorem insert_surjective (q : Model k Y) (r : Ioi (0:ℝ)) (x : Rescaling (Model k Y) r) :
    ∃ (u : Flat k) (y : Rescaling Y r), insert q r u y = x := by
  refine ⟨r.val⁻¹ • (x.val.fst - q.fst),⟨x.val.snd⟩,?_⟩
  rw [insert,smul_inv_smul₀ r.property.ne',sub_add_cancel]
  rfl

theorem insert_dist_sq (q : Model k Y) (r : Ioi (0:ℝ)) (u v : Flat k) (x y : Rescaling Y r) :
    dist (insert q r u x) (insert q r v y) ^ 2 = dist u v ^ 2 + dist x y ^ 2 := by
  rw [Rescaling.dist_eq, div_pow,prod_dist_sq]
  change (dist (r.val • u + q.fst) (r.val • v + q.fst) ^ 2 +
    dist x.val y.val ^ 2) / r.val ^ 2 = _
  rw [dist_add_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos r.property,Rescaling.dist_eq,
    div_pow,mul_pow,add_div,mul_div_cancel_left₀ _ (pow_ne_zero _ r.property.ne')]

theorem insert_fiber (q : Model k Y) (r : Ioi (0:ℝ)) (u : Flat k) (x y : Rescaling Y r) :
    dist (insert q r u x) (insert q r u y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,insert_dist_sq,dist_self,zero_pow (by decide : 2 ≠ 0),
      zero_add]

/-- With the first distance unchanged, an error in the second distance
contributes at most the same error to the Euclidean product distance. -/
private theorem component_error {A B a b c ε : ℝ}
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hu : A^2 = c^2+a^2) (hv : B^2 = c^2+b^2) (he : a ≤ b+ε) :
    A ≤ B+ε := by
  have h : b ≤ B := le_of_sq_le_sq (hv.symm ▸ le_add_of_nonneg_left (sq_nonneg c)) hB
  apply le_of_sq_le_sq _ (add_nonneg hB hε)
  nlinarith only [hu,hv,pow_le_pow_left₀ ha he 2,mul_le_mul_of_nonneg_right h hε]

theorem insert_error (q : Model k Y) (r : Ioi (0:ℝ)) (x y : Model k Z)
    (s t : Rescaling Y r) {ε : ℝ} (hε : 0 ≤ ε)
    (h : |dist s t - dist x.snd y.snd| ≤ ε) :
    |dist (insert q r x.fst s) (insert q r y.fst t) - dist x y| ≤ ε := by
  have h₁ := insert_dist_sq q r x.fst y.fst s t
  have h₂ := prod_dist_sq x y
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have ht := component_error dist_nonneg dist_nonneg hε h₁ h₂ (by linarith)
  have hs := component_error dist_nonneg dist_nonneg hε h₂ h₁ (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Project a net of a rescaled product to the ball with the same
radius on the second factor. The number of points can only decrease. -/
theorem project_net {R ε : ℝ} (q : Model k Y) (r : Ioi (0:ℝ))
    (S : Finset (Rescaling (Model k Y) r))
    (hb : ∀ x ∈ S, dist x ⟨q⟩ ≤ R)
    (hd : ∀ x ∈ closedBall (⟨q⟩ : Rescaling (Model k Y) r) R, ∃ y ∈ S, dist x y ≤ ε) :
    ∃ T : Finset (Rescaling Y r), T.card ≤ S.card ∧ (∀ x ∈ T, dist x ⟨q.snd⟩ ≤ R) ∧
      ∀ x ∈ closedBall (⟨q.snd⟩ : Rescaling Y r) R, ∃ y ∈ T, dist x y ≤ ε := by
  classical
  let π : Rescaling (Model k Y) r → Rescaling Y r := fun x => ⟨x.val.snd⟩
  have hp (x y : Rescaling (Model k Y) r) : dist (π x) (π y) ≤ dist x y :=
    div_le_div_of_nonneg_right (WithLp.dist_snd_le x.val y.val) r.property.le
  refine ⟨S.image π,Finset.card_image_le,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (hp y ⟨q⟩).trans (hb y hy)
  intro x hx
  let w : Rescaling (Model k Y) r := ⟨WithLp.toLp 2 (q.fst,x.val)⟩
  have hw : w ∈ closedBall (⟨q⟩ : Rescaling (Model k Y) r) R := by
    change dist (WithLp.toLp 2 (q.fst,x.val)) (WithLp.toLp 2 (q.fst,q.snd)) / r.val ≤ R
    rw [factor_dist]
    exact mem_closedBall.mp hx
  obtain ⟨y,hy,he⟩ := hd w hw
  exact ⟨π y,Finset.mem_image_of_mem π hy,(hp w y).trans he⟩

/-- A residual pointed limit gives the product pointed limit at the
same scales and moving centers. Density is used at half the desired
accuracy. Distortion on a slightly larger ball then controls the
distance of the preimage from the origin of the limiting product. -/
def liftLimit (q : ℕ → Model k Y) (r : ℕ → Ioi (0:ℝ)) {z : Z}
    (L : PointedLimit z (fun i => Rescaling Y (r i)) (fun i => ⟨(q i).snd⟩)) :
    PointedLimit (WithLp.toLp 2 ((0 : Flat k),z))
      (fun i => Rescaling (Model k Y) (r i)) (fun i => ⟨q i⟩) where
  sample i x := insert (q i) (r i) x.fst (L.sample i x.snd)
  base i := by
    change insert (q i) (r i) 0 (L.sample i z) = _
    rw [L.base,insert_base]
  distortion := by
    intro R hR ε hε
    filter_upwards [L.distortion R hR ε hε] with i hi
    intro x hx y hy
    refine insert_error (q i) (r i) x y _ _ hε.le (hi _ ?_ _ ?_)
    · exact mem_closedBall.mpr ((WithLp.dist_snd_le x _).trans (mem_closedBall.mp hx))
    exact mem_closedBall.mpr ((WithLp.dist_snd_le y _).trans (mem_closedBall.mp hy))
  dense := by
    intro R hR ε hε
    have hδ := half_pos hε
    filter_upwards [L.dense R hR (ε/2) hδ,
      L.distortion (R+ε/2) (by positivity) (ε/2) hδ] with i hi hd
    intro w hw
    obtain ⟨u,y,rfl⟩ := insert_surjective (q i) (r i) w
    have hy : y ∈ closedBall (⟨(q i).snd⟩ : Rescaling Y (r i)) R := by
      refine mem_closedBall.mpr (le_trans ?_ (mem_closedBall.mp hw))
      exact div_le_div_of_nonneg_right
        (WithLp.dist_snd_le (insert (q i) (r i) u y).val (q i)) (r i).property.le
    obtain ⟨v,hv,he⟩ := hi y hy
    let x : Model k Z := WithLp.toLp 2 (u,v)
    let o : Model k Z := WithLp.toLp 2 (0,z)
    have he' : dist (insert (q i) (r i) u (L.sample i v)) (insert (q i) (r i) u y) ≤ ε/2 :=
      (insert_fiber ..).le.trans he
    refine ⟨x,?_,he'.trans (half_lt_self hε).le⟩
    have h := insert_error (q i) (r i) x o (L.sample i v) (L.sample i z) hδ.le
      (hd _ hv _ (mem_closedBall_self (by positivity)))
    change |dist (insert (q i) (r i) u (L.sample i v)) (insert (q i) (r i) 0 (L.sample i z)) -
      dist x o| ≤ ε/2 at h
    rw [L.base,insert_base] at h
    have hnear := (dist_triangle _ _ _).trans (add_le_add he' (mem_closedBall.mp hw))
    show dist x o ≤ R+ε
    linarith only [hnear,(abs_le.mp h).1]

/-- Keep the exact sequence of scales when passing to the product. -/
def liftBlowup (q : ℕ → Model k Y) {z : Z}
    (A : MovingBlowup (fun i => (q i).snd) z) :
    MovingBlowup q (WithLp.toLp 2 ((0 : Flat k),z)) :=
  ⟨A.scale,A.vanishes,liftLimit q A.scale A.limit⟩

end ProductBlowup

/-- Blow up a split moving limit of a nonnegative Ricci model at any
sequence of centers and shrinking scales. A single subsequence produces
the residual limit and its Euclidean product. -/
theorem MovingLimit.product_blowup {X : Type*} [MetricSpace X] {p : X} {m k : ℕ}
    {Y : Type} [MetricSpace Y] [ProperSpace Y] {o : Model k Y}
    (h : MovingLimit p o) (M : RicciModel m 0 X) (q : ℕ → Model k Y)
    (r : ℕ → Ioi (0:ℝ)) (hr : ∀ i, (r i).val ≤ 1)
    (ht : Tendsto (fun i => (r i).val) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (Z : Type) (_ : MetricSpace Z) (_ : ProperSpace Z) (z : Z),
      StrictMono φ ∧ Nonempty (PointedLimit z (fun i => Rescaling Y (r (φ i)))
        (fun i => ⟨(q (φ i)).snd⟩)) ∧
      Nonempty (PointedLimit (WithLp.toLp 2 ((0 : Flat k),z))
        (fun i => Rescaling (Model k Y) (r (φ i))) (fun i => ⟨q (φ i)⟩)) := by
  obtain ⟨W,d,N,c,⟨L⟩⟩ := h.ricci_limit M
  let _ : ∀ i, MetricSpace (W i) := d
  have hn (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
      ∃ C : ℕ, ∀ i, ∃ S : Finset (Rescaling Y (r i)), S.card ≤ C ∧
        (∀ x ∈ S, dist x ⟨(q i).snd⟩ ≤ R) ∧
        ∀ x ∈ closedBall (⟨(q i).snd⟩ : Rescaling Y (r i)) R,
          ∃ y ∈ S, dist x y ≤ ε := by
    obtain ⟨C,hC⟩ := L.moving_rescaling_nets N (K := 0) (fun _ => le_rfl) q r hr R ε hR hε
    refine ⟨C,fun i => ?_⟩
    obtain ⟨S,hS,hb,hd⟩ := hC i
    obtain ⟨T,hT,ht'⟩ := ProductBlowup.project_net (q i) (r i) S hb hd
    exact ⟨T,hT.trans hS,ht'⟩
  obtain ⟨φ,Z,dZ,z,hφ,hZ,⟨H⟩⟩ :=
    exists_pointed_limit_of_nets (X := fun i => Rescaling Y (r i))
      (p := fun i => ⟨(q i).snd⟩) hn
  let _ : MetricSpace Z := dZ
  let A : MovingBlowup (fun i => (q (φ i)).snd) z :=
    ⟨r ∘ φ,ht.comp hφ.tendsto_atTop,H⟩
  exact ⟨φ,Z,dZ,hZ,z,hφ,⟨H⟩,⟨(ProductBlowup.liftBlowup (q ∘ φ) A).limit⟩⟩

end CheegerColding.BlowDown
