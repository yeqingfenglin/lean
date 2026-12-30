import Applications.ConePotentialSharp
import Applications.RadialFrequencyMoments

/-!
# Joint control of finitely many radial estimates

A statement valid for all sharp potentials on sufficiently large
multiples of the reference ball, at sufficiently good accuracy,
can be combined with any finite number of such statements.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace CheegerColding.RadialFrequency

open PoincareMT PoincareMT.LeviCivitaData KahlerRigidity.ExtremalSplit
open scoped Manifold Bundle ENNReal

variable {m : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g}

local notation "Iᵣ" => (𝓡 (m+1))
local notation "I₀" => 𝓘(ℝ,ℝ)
local notation "TX" => TangentSpace (𝓡 (m+1))


open KahlerRigidity.Liu
open ConePotential (Sharp hessianError hessianError_nonneg)

variable {p : X} {u f : X → ℝ} {K : ParallelComplexStructure D}
  {V R L δ ε : ℝ}

def OnLargeScale (K : ParallelComplexStructure D) (p : X) (P : ℝ → (X → ℝ) → Prop) :=
  ∀ᶠ L : ℝ in atTop, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ R : ℝ in atTop,
    ∀ u, Sharp K p (L*R) δ u → P R u

theorem OnLargeScale.and {P Q : ℝ → (X → ℝ) → Prop}
    (hP : OnLargeScale K p P) (hQ : OnLargeScale K p Q) :
    OnLargeScale K p (fun R u => P R u ∧ Q R u) := by
  filter_upwards [hP,hQ] with L h₁ h₂
  filter_upwards [h₁,h₂] with δ h₁ h₂
  filter_upwards [h₁,h₂] with R h₁ h₂ u hu using ⟨h₁ u hu,h₂ u hu⟩

theorem OnLargeScale.finite {ι : Type*} (s : Finset ι) {P : ι → ℝ → (X → ℝ) → Prop}
    (hP : ∀ i ∈ s, OnLargeScale K p (P i)) :
    OnLargeScale K p (fun R u => ∀ i ∈ s, P i R u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [OnLargeScale]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hP ⊢
    exact hP.1.and (ih hP.2)

structure VolumeControl (g : RiemannianMetric (m+1) X) (p : X) (V : ℝ) : Prop where
  pos : 0 < V
  bound : ∀ R s : ℝ, 0 < R → 0 < s → g.volumeMeasure.real (ball p (s*R)) ≤
    V*s^(m+1)*g.volumeMeasure.real (ball p R)

variable [ConnectedSpace X]

open RiemannianMetric

theorem volume_control {n : ℕ} (K : ParallelComplexStructure D)
    (hdim : m+1 = 2*n) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : KahlerRigidity.MaximalVolumeGrowth g.volumeMeasure n) (p : X) :
    ∃ V, VolumeControl g p V := by
  let M := ConePotential.coneModel K hc hd hb
  let v := BlowDown.asymptoticRatio M p
  have hv : 0 < v := (BlowDown.maximalVolumeGrowth_iff M p hdim).mp hvol
  let E := euclideanUnitBallVolume (m+1)
  have he : 0 < E := euclideanUnitBallVolume_pos _
  refine ⟨E / v,div_pos he hv,fun R s hR hs => ?_⟩
  have h₁ := BlowDown.volume_lower M p p hR
  have h₂ := (div_le_iff₀ (pow_pos (mul_pos hs hR) (m+1))).mp
    (BlowDown.ratio_le_euclidean M p (mul_pos hs hR))
  refine h₂.trans ?_
  calc
    E * (s*R)^(m+1) = E/v*s^(m+1)*(v*R^(m+1)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem OnLargeScale.obtain_potential {n : ℕ} (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hvol : KahlerRigidity.MaximalVolumeGrowth g.volumeMeasure n)
    {P : ℝ → (X → ℝ) → Prop} (hP : OnLargeScale K p P) :
    ∀ᶠ R : ℝ in atTop, ∃ u, P R u := by
  obtain ⟨L,hL,h⟩ := ((eventually_gt_atTop 0).and hP).exists
  obtain ⟨δ,hδ,h⟩ := ((eventually_mem_nhdsWithin).and h).exists
  have ht : Tendsto (fun R : ℝ => L*R) atTop atTop := tendsto_id.const_mul_atTop hL
  filter_upwards [h,ht.eventually (K.sharp_cone_potential_of_volume hm hdim hc hd hb hvol p hδ)]
    with R h₁ h₂
  obtain ⟨u,hu⟩ := h₂
  exact ⟨u,h₁ u hu⟩

omit [ConnectedSpace X] in
theorem restrict_mean (hv : VolumeControl g p V) (hR : 0 < R) (hL : 1 ≤ L)
    {w : X → ℝ} {t : ℝ} (h : MeanBound g.volumeMeasure (ball p (L*R)) w t)
    (hn : ∀ x, 0 ≤ w x) (ht : 0 ≤ t) :
    MeanBound g.volumeMeasure (ball p R) w (t*(V*L^(m+1))) := by
  have hsub := ball_subset_ball (x:=p) (le_mul_of_one_le_left hR.le hL)
  refine ⟨h.integrable.mono_set hsub,?_⟩
  rw [mul_assoc]
  exact (setIntegral_mono_set h.integrable (Eventually.of_forall hn)
    (Eventually.of_forall hsub)).trans (h.le.trans
      (mul_le_mul_of_nonneg_left (hv.bound _ _ hR (one_pos.trans_le hL)) ht))

theorem eventually_small {F : ℝ → ℝ} (hF : Continuous F) (hz : F 0 = 0)
    {a : ℝ} (ha : 0 < a) : ∀ᶠ δ : ℝ in 𝓝[>] 0, F δ ≤ a :=
  (hF.continuousWithinAt.eventually (gt_mem_nhds (hz.trans_lt ha))).mono fun _ h => h.le

omit [ConnectedSpace X] in
theorem sharp_at_scale (hv : VolumeControl g p V) (hε : 0 < ε) :
    OnLargeScale K p (fun R u => Sharp K p R ε u) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ ≤ ε ∧ δ*L^2 ≤ ε ∧ δ*(V*L^(m+1)) ≤ ε ∧ δ*L^2*(V*L^(m+1)) ≤ ε := by
    refine (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and ?_
    repeat' first
      | apply Eventually.and
      | exact eventually_small (by fun_prop) (by simp) hε
  filter_upwards [hs] with δ hh
  obtain ⟨hδ,h₁,h₂,h₃,h₄⟩ := hh
  filter_upwards [eventually_gt_atTop 0] with R hR u hu
  have hsub := ball_subset_ball (x:=p) (le_mul_of_one_le_left hR.le hL)
  have hδ' : δ*(L*R)^2 ≤ ε*R^2 := by
    rw [mul_pow,←mul_assoc]
    gcongr
  refine ⟨hu.smooth,fun x hx => hu.laplacian x (hsub hx),
    fun x hx => (hu.value x (hsub hx)).trans hδ',?_,?_,?_,?_⟩
  · intro x hx v
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ _) (inner_nonneg g x v)).trans
      (hu.levi x (hsub hx) v)
  · exact fun x hx => (hu.gradient x (hsub hx)).trans (add_le_add_right hδ' _)
  · exact (restrict_mean hv hR hL hu.hessianMean
      (hessianError_nonneg D u) hδ.le).weaken h₃
  · refine (restrict_mean hv hR hL hu.gradientMean (fun _ => abs_nonneg _)
      (by positivity)).weaken ?_
    exact (le_of_eq (by ring : δ*(L*R)^2*(V*L^(m+1)) =
      δ*L^2*(V*L^(m+1))*R^2)).trans (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))

end CheegerColding.RadialFrequency
