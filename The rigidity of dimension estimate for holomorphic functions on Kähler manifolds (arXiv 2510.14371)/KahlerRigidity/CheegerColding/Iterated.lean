import KahlerRigidity.CheegerColding.Tangent
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Lines in tangents of residual factors

An isometrically embedded factor of a blow-down has uniform packing
bounds at all centers and scales. At an interior point of a nonconstant
geodesic segment, every proper tangent contains a line through its origin.
These statements do not require the existence of Euclidean regular points.
-/

noncomputable section
namespace KahlerRigidity.CheegerColding

open Filter MeasureTheory Metric
open scoped Topology

variable {X Z Y T : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace Y] [MetricSpace T]
  {p : Z} {o : T} {y : Y}

/-- The product distance formula for arbitrary metric factors. -/
theorem prod_dist_sq (x z : WithLp 2 (Z × Y)) :
    dist x z ^ 2 = dist x.fst z.fst ^ 2 + dist x.snd z.snd ^ 2 := by
  have h : dist x z = Real.sqrt (dist x.fst z.fst ^ 2 + dist x.snd z.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal),
      Real.sqrt_eq_rpow]
    norm_num
  rw [h,Real.sq_sqrt (by positivity)]

/-- A slice is an exact isometric embedding. -/
theorem prod_slice_isometry (p : Z) :
    Isometry (fun y : Y => WithLp.toLp 2 (p,y)) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
  simp

section Nets

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- A fixed basepoint in the original space is unnecessary for packing.
The centers of the model balls may also lie in an embedded subspace. -/
theorem BlowDown.subspace_nets (D : BlowDown X p)
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    {j : Y → Z} (hj : Isometry j) (q : Y) (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (hd : δ ≤ R) :
    ∃ N : ℕ, ∀ s : ℝ, 0 < s → ∃ z : Fin N → Y, (∀ a, dist (z a) q / s ≤ R) ∧
      ∀ x, dist x q / s ≤ R → ∃ a, dist x (z a) / s ≤ δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((24 * R / δ)^(2*n))
  refine ⟨N,fun s hs => ?_⟩
  by_contra h
  obtain ⟨z,hz,hsep⟩ := separated_of_no_net q hR h
  obtain ⟨i,ha⟩ := (D.approx (R*s + dist (j q) p) (by positivity) (δ*s/2) (by positivity)).exists
  let r := D.scale i
  have hr : 0 < r := D.pos i
  let f := D.sample i ∘ j
  have hrad (a : Fin N) : dist (z a) q ≤ R*s := (div_le_iff₀ hs).mp (hz a)
  have ho (a : Fin N) : dist (j (z a)) p ≤ R*s + dist (j q) p :=
    (dist_triangle _ (j q) _).trans (add_le_add_left (by rw [hj.dist_eq]; exact hrad a) _)
  have hsmall : 0 < δ*s*r/4 := by positivity
  have hle : δ*s*r/4 ≤ 2*R*s*r := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs.le) hr.le,
      mul_pos (mul_pos hR hs) hr]
  have hpack := packing_bound bg hf hpos (f q) (f ∘ z) hsmall hle (by
    intro a
    apply (div_le_iff₀ hr).mp
    have hu := (abs_le.mp (ha.distortion _ (j q) (ho a)
      (le_add_of_nonneg_left (by positivity)))).2
    rw [hj.dist_eq] at hu
    simp only [Function.comp_apply,f,r]
    linarith only [hu,hrad a,mul_le_mul_of_nonneg_right hd hs.le,mul_pos hR hs]) (by
    intro a b hab
    rw [show δ*s*r/4 + δ*s*r/4 = δ*s/2*r by ring, ← le_div_iff₀ hr]
    have hu := (abs_le.mp (ha.distortion _ _ (ho a) (ho b))).1
    rw [hj.dist_eq] at hu
    simp only [Function.comp_apply,f,r]
    linarith only [hu,(lt_div_iff₀ hs).mp (hsep a b hab)])
  rw [Fintype.card_fin,show 3 * (2*R*s*r) / (δ*s*r/4) = 24 * R / δ by field_simp; ring] at hpack
  exact hN.not_ge hpack

end Nets

/-- Lift a long segment of the rescaled geodesic to the tangent. Points
outside the chosen interval may be sent to the basepoint. -/
private theorem approximate_line (γ : ℝ → Y) {a : ℝ} (ha : 0 < a)
    (hγ : ∀ s ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc (-a) a, dist (γ s) (γ t) = dist s t)
    (ht : TangentAt (γ 0) o) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ u : ℝ → T, (∀ t, dist (u t) o ≤ |t| + δ) ∧
      ∀ t w, |t| ≤ R → |w| ≤ R → |dist (u t) (u w) - dist t w| ≤ 3*δ := by
  obtain ⟨s,g,hs,hsa,hg,hap⟩ := ht (R+δ) (by positivity) δ hδ (a/R) (by positivity)
  have hmem (t : ℝ) (ht : |t| ≤ R) : s*t ∈ Set.Icc (-a) a := by
    apply abs_le.mp
    rw [abs_mul,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left ht hs.le).trans ((lt_div_iff₀ hR).mp hsa).le
  have hdist (t w : ℝ) (ht : |t| ≤ R) (hw : |w| ≤ R) :
      dist (γ (s*t)) (γ (s*w)) / s = dist t w := by
    rw [hγ _ (hmem t ht) _ (hmem w hw),Real.dist_eq,Real.dist_eq,← mul_sub,
      abs_mul,abs_of_pos hs,mul_div_cancel_left₀ _ hs.ne']
  have hex (t : ℝ) : ∃ z : T, dist z o ≤ |t| + δ ∧
      (|t| ≤ R → dist (γ (s*t)) (g z) / s ≤ δ) := by
    by_cases ht : |t| ≤ R
    · have he : dist (γ (s*t)) (g o) / s = |t| := by
        rw [hg]
        simpa only [mul_zero,Real.dist_eq,sub_zero] using hdist t 0 ht (by simp [hR.le])
      obtain ⟨z,hz,hz'⟩ := hap.dense (γ (s*t)) (by rw [he]; linarith)
      exact ⟨z,by rw [he] at hz; exact hz,fun _ => hz'⟩
    exact ⟨o,by rw [dist_self]; positivity,fun h => (ht h).elim⟩
  choose u hu he using hex
  refine ⟨u,hu,fun t w ht hw => ?_⟩
  have hm := abs_le.mp (hap.distortion (u t) (u w) ((hu t).trans (by linarith))
    ((hu w).trans (by linarith)))
  have hl := div_le_div_of_nonneg_right
    (dist_triangle4_left (γ (s*t)) (γ (s*w)) (g (u t)) (g (u w))) hs.le
  have hr := div_le_div_of_nonneg_right
    (dist_triangle4_right (γ (s*t)) (γ (s*w)) (g (u t)) (g (u w))) hs.le
  rw [add_div,add_div,hdist t w ht hw] at hl hr
  rw [abs_le]
  constructor <;> linarith only [hm,hl,hr,he t ht,he w hw]

/-- A tangent at an interior point of a geodesic segment contains a line.
Compactness of a product of balls lets us pass to a cluster point on all
real parameters at once, with no regularity assumed of the lifting maps. -/
theorem TangentAt.line [ProperSpace T] (γ : ℝ → Y) {a : ℝ} (ha : 0 < a)
    (hγ : ∀ s ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc (-a) a, dist (γ s) (γ t) = dist s t)
    (ht : TangentAt (γ 0) o) : ∃ l : ℝ → T, Isometry l ∧ l 0 = o := by
  let R := fun i : ℕ => (i : ℝ) + 1
  have hR (i : ℕ) : 0 < R i := by unfold R; positivity
  have hδ : Tendsto (fun i => 1 / R i) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose u hu he using fun i => approximate_line γ ha hγ ht (hR i) (one_div_pos.mpr (hR i))
  have hK := isCompact_univ_pi (fun t : ℝ => isCompact_closedBall o (|t|+1))
  obtain ⟨l,_,hl⟩ := hK.exists_mapClusterPt (f := atTop) (u := u) (by
    rw [le_principal_iff,mem_map]
    apply Eventually.of_forall
    intro i t _
    have h₁ : 1 ≤ R i := le_add_of_nonneg_left (Nat.cast_nonneg i)
    exact mem_closedBall.mpr ((hu i t).trans
      (add_le_add_right ((div_le_iff₀ (hR i)).mpr (by simpa using h₁)) _)))
  refine ⟨l,Isometry.of_dist_eq ?_,?_⟩
  · intro t w
    by_contra h
    let ε := |dist (l t) (l w) - dist t w| / 4
    have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
    have hclosed : IsClosed {v : ℝ → T | |dist (v t) (v w) - dist t w| ≤ 3*ε} :=
      isClosed_le (((continuous_apply t).dist (continuous_apply w)).sub continuous_const).abs
        continuous_const
    have hsmall := hclosed.mem_of_mapClusterPt hl (by
      filter_upwards [hδ.eventually (gt_mem_nhds hε),hup.eventually (eventually_ge_atTop |t|),
        hup.eventually (eventually_ge_atTop |w|)] with i hi ht hw
      exact (he i t w ht hw).trans (mul_le_mul_of_nonneg_left hi.le (by norm_num)))
    change |dist (l t) (l w) - dist t w| ≤ 3*ε at hsmall
    unfold ε at hε hsmall
    linarith
  · by_contra h
    have hp := dist_pos.mpr h
    have hclosed : IsClosed {v : ℝ → T | dist (v 0) o ≤ dist (l 0) o / 2} :=
      isClosed_le ((continuous_apply 0).dist continuous_const) continuous_const
    have hsmall := hclosed.mem_of_mapClusterPt hl (by
      filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hp))] with i hi
      exact (hu i 0).trans (by simpa using hi.le))
    exact (half_lt_self hp).not_ge hsmall

/-- Every residual factor containing a segment has a proper tangent with
an isometrically embedded real line. -/
theorem tangent_with_line {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {n : ℕ}
    (bg : ∀ x, BishopGromov μ n x)
    (hf : ∀ x r, 0 < r → μ (ball x r) ≠ ⊤) (hpos : ∀ x r, 0 < r → 0 < μ (ball x r))
    (D : BlowDown X (WithLp.toLp 2 ((0 : E),y))) (γ : ℝ → Y) {a : ℝ} (ha : 0 < a)
    (hγ : ∀ s ∈ Set.Icc (-a) a, ∀ t ∈ Set.Icc (-a) a, dist (γ s) (γ t) = dist s t) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : ProperSpace T) (o : T),
      TangentAt (γ 0) o ∧ ∃ l : ℝ → T, Isometry l ∧ l 0 = o := by
  obtain ⟨T,m,proper,o,ht⟩ := exists_tangentAt_of_nets (γ 0)
    (D.subspace_nets bg hf hpos (prod_slice_isometry (Y := Y) (0 : E)) (γ 0))
  exact ⟨T,m,proper,o,ht,TangentAt.line γ ha hγ ht⟩

/-- If one leg of a right triangle changes by at most `δ`, the
hypotenuse changes by at most `δ`. -/
private theorem hypotenuse_bound {x y a b c δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hex : x^2 = c^2 + a^2) (hey : y^2 = c^2 + b^2) (hab : a ≤ b + δ) :
    x ≤ y + δ := by
  have hby : b ≤ y := (sq_le_sq₀ hb hy).mp (by rw [hey]; exact le_add_of_nonneg_left (sq_nonneg _))
  apply (sq_le_sq₀ hx (add_nonneg hy hd)).mp
  nlinarith only [hex,hey,pow_le_pow_left₀ ha hab 2,mul_le_mul_of_nonneg_right hby hd]

/-- Passing to tangents preserves an existing Euclidean product factor.
The Euclidean coordinate is dilated by the same scale as the map to the
residual factor. -/
theorem TangentAt.euclidean_prod (h : TangentAt y o) (k : ℕ) :
    TangentAt (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)),y))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)),o)) := by
  let E := EuclideanSpace ℝ (Fin k)
  let p := WithLp.toLp 2 ((0 : E),o)
  intro R hR ε hε l hl
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨s,g,hs,hsl,hg,ha⟩ := h (R+δ) (by positivity) δ hδ l hl
  let f : WithLp 2 (E × T) → WithLp 2 (E × Y) :=
    fun u => WithLp.toLp 2 (s • u.fst,g u.snd)
  have hdist (u v : WithLp 2 (E × T)) (hu : dist u.snd o ≤ R+δ) (hv : dist v.snd o ≤ R+δ) :
      |dist (f u) (f v) / s - dist u v| ≤ δ := by
    have he : (dist (f u) (f v) / s)^2 =
        dist u.fst v.fst ^ 2 + (dist (g u.snd) (g v.snd) / s)^2 := by
      rw [div_pow,prod_dist_sq,add_div,← div_pow,← div_pow]
      have hx : dist (f u).fst (f v).fst / s = dist u.fst v.fst := by
        change dist (s • u.fst) (s • v.fst) / s = _
        rw [dist_smul₀, Real.norm_eq_abs,abs_of_pos hs,mul_div_cancel_left₀ _ hs.ne']
      rw [hx]
      rfl
    have h₁ := abs_le.mp (ha.distortion _ _ hu hv)
    have h₀ : 0 ≤ dist (f u) (f v) / s := div_nonneg dist_nonneg hs.le
    have h₂ : 0 ≤ dist (g u.snd) (g v.snd) / s := div_nonneg dist_nonneg hs.le
    rw [abs_le]
    constructor
    · have ht := hypotenuse_bound dist_nonneg h₀ dist_nonneg h₂ hδ.le (prod_dist_sq u v) he
        (by linarith only [h₁])
      linarith only [ht]
    · have ht := hypotenuse_bound h₀ dist_nonneg h₂ dist_nonneg hδ.le he (prod_dist_sq u v)
        (by linarith only [h₁])
      linarith only [ht]
  refine ⟨s,f,hs,hsl,by simp [f,hg],?_,?_⟩
  · intro u v hu hv
    exact (hdist u v ((WithLp.dist_snd_le u p).trans (hu.trans (by linarith)))
      ((WithLp.dist_snd_le v p).trans (hv.trans (by linarith)))).trans (half_le_self hε.le)
  · intro x hx
    have hx' : dist x.snd (g o) / s ≤ R :=
      (div_le_div_of_nonneg_right (WithLp.dist_snd_le x (f p)) hs.le).trans hx
    obtain ⟨b,hb,hxb⟩ := ha.dense x.snd (hx'.trans (by linarith))
    let u := WithLp.toLp 2 (s⁻¹ • x.fst,b)
    have hnear : dist x (f u) / s ≤ δ := by
      have he : dist x (f u) = dist x.snd (g b) := by
        rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,prod_dist_sq]
        simp [f,u,smul_inv_smul₀ hs.ne']
      rw [he]
      exact hxb
    refine ⟨u,?_,hnear.trans (half_le_self hε.le)⟩
    have hu := (abs_le.mp (hdist u p (hb.trans (add_le_add_left hx' _))
      (by change dist o o ≤ _; rw [dist_self]; positivity))).1
    have ht := div_le_div_of_nonneg_right (dist_triangle (f u) x (f p)) hs.le
    rw [add_div,dist_comm (f u) x] at ht
    change dist u p ≤ dist x (f p) / s + ε
    linarith only [hu,ht,hnear,show 2*δ = ε by unfold δ; ring]

end KahlerRigidity.CheegerColding
