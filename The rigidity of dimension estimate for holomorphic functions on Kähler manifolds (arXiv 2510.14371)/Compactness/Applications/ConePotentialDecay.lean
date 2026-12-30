import Applications.ConePotentialInterior

/-!
# From averaged defects to pointwise bounds at the inner scale
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open PoincareMT.LeviCivitaData.Dirichlet
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

variable {m : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))

variable {u w : X → ℝ} {Ω : Set X}

open KahlerRigidity.Liu

variable {p z : X} {R C a : ℝ}

def volumeFactor (m : ℕ) : ℝ := (48:ℝ)^(m+1)

theorem volumeFactor_pos (m : ℕ) : 0 < volumeFactor m := by
  unfold volumeFactor
  positivity

def pointFactor (m : ℕ) (C : ℝ) : ℝ :=
  interiorFactor m (C*48) * volumeFactor m

theorem pointFactor_pos (m : ℕ) (C : ℝ) : 0 < pointFactor m C :=
  mul_pos (interiorFactor_pos _ _) (volumeFactor_pos _)

variable (D : LeviCivitaData g)
  (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
  (hb : ∀ y v, 0 ≤ D.ricci y v v)

include hc hd hb

theorem relative_volume (p : X) (hR : 0 < R) :
    g.volumeMeasure.real (ball p (48*R)) ≤ volumeFactor m * g.volumeMeasure.real (ball p R) := by
  let M : RicciModel m 0 X :=
    { g := g
      D := D
      complete := hc
      intrinsic := hd
      nonneg := le_rfl
      ricci := fun x v => by simpa using hb x v }
  have h := BlowDown.ratio_antitone M p hR (show 0 < 48*R by positivity) (by linarith)
  have h' := (div_le_div_iff₀ (by positivity : 0 < (48*R)^(m+1)) (pow_pos hR _)).mp h
  rw [mul_pow,← mul_assoc,mul_comm (M.volume.real (ball p R))] at h'
  exact le_of_mul_le_mul_right h' (pow_pos hR _)

theorem restrict_mean (hR : 0 < R) (ha : 0 ≤ a) (hw : ∀ x, 0 ≤ w x)
    (h : MeanBound g.volumeMeasure (ball p (48*R)) w a) :
    MeanBound g.volumeMeasure (ball p R) w (volumeFactor m * a) := by
  have hsub := ball_subset_ball (x:=p) (show R ≤ 48*R by linarith)
  refine ⟨h.integrable.mono_set hsub,?_⟩
  refine (setIntegral_mono_set h.integrable (ae_of_all _ hw)
    (Eventually.of_forall fun _ hy => hsub hy)).trans (h.le.trans ?_)
  rw [mul_comm (volumeFactor m),mul_assoc]
  exact mul_le_mul_of_nonneg_left (relative_volume D hc hd hb p hR) ha

theorem point_of_mean (hm : 0 < m) (hR : 0 < R)
    (hu : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ u)
    (hΔ : ∀ y ∈ ball p (48*R), D.laplacian u y = (m:ℝ)+1)
    (hg : ∀ y ∈ ball p (48*R), g.tangentNorm y (D.gradient u y) ≤ C*(48*R))
    (hw : ContMDiff Iᵣ 𝓘(ℝ,ℝ) ∞ w)
    (hwΔ : ∀ y ∈ ball p (48*R), 0 ≤ D.laplacian w y)
    (hp : ∀ y, 0 < w y) (ha : 0 ≤ a)
    (h : MeanBound g.volumeMeasure (ball p (48*R)) (fun x => w x^2) a)
    (hz : z ∈ ball p R) : (w z)^2 ≤ pointFactor m C * a := by
  let _ : ProperSpace X := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  let _ : g.volumeMeasure.IsOpenPosMeasure := g.volumeMeasure_isOpenPosMeasure
  have hpos : 0 < g.volumeMeasure.real (ball p R) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr hR)).ne'
      measure_ball_lt_top.ne
  have hs : ball p (8*R) ⊆ ball p (48*R) := ball_subset_ball (by linarith)
  have huΔ (x : X) (hx : x ∈ ball p (8*R)) : 1 ≤ D.laplacian u x := by
    rw [hΔ x (hs hx)]
    simp
  have hug (x : X) (hx : x ∈ ball p (8*R)) :
      g.tangentNorm x (D.gradient u x) ≤ C*48*R := by
    rw [mul_assoc]
    exact hg x (hs hx)
  apply le_of_mul_le_mul_right _ hpos
  refine (interior_mean D hm hc hd hb hR hu hw huΔ hug hwΔ hp h.integrable hz).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (h.le.trans (mul_le_mul_of_nonneg_left (relative_volume D hc hd hb p hR) ha))
    (interiorFactor_pos m (C*48)).le).trans_eq ?_
  unfold pointFactor
  ring

end CheegerColding.ConePotential
