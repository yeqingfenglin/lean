import Applications.MixedLimitFrame
import KahlerRigidity.FlatHolomorphic
import KahlerRigidity.MixedLimitGram

/-!
# A common limiting array of ordinary and rotated Gram matrices

Pass to the subsequence only once, using a unitary tangent frame at a
single sample near the basepoint of each manifold.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

open Set Filter MeasureTheory PoincareMT Metric
open scoped Manifold ContDiff Topology Bundle InnerProductSpace ENNReal
open CheegerColding CheegerColding.GradientEstimate KahlerRigidity.Liu

namespace KahlerRigidity.CheegerColding.MixedLimit

section SingleFrame

variable {m n k : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {x p : X} {u v f h : X → ℝ} {δ : ℝ}

local notation "Iᵣ" => 𝓡 (m+1)


local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)

theorem Frame.columns {pull : X → E} {ε : ℝ} {u : Fin k → X → ℝ} {C : Fin k → Fin k → ℝ}
    (hu : Frame K p pull ε u C) (hε : ε ≤ 1/2) (hdim : m+1 = 2*n) :
    ∃ v : Fin k → H, (∀ a, ‖v a‖ ≤ harmonicLip m) ∧ ∀ a b,
      |⟪v a,v b⟫_ℝ - (if a = b then 1 else 0)| ≤ ε ∧
      |⟪Complex.I • v a,v b⟫_ℝ - C a b| ≤ ε := by
  obtain ⟨y,hy,hgood⟩ := hu.sample p (mem_ball_self (by norm_num))
  have hy' : y ∈ ball p 10 := ball_subset_ball (by linarith : ε ≤ 10) hy
  obtain ⟨L,hL,hJ⟩ := K.hermitian_frame hdim y
  let v (a) := L.symm (D.gradient (u a) y)
  have he (a) : L (v a) = D.gradient (u a) y := L.apply_symm_apply _
  refine ⟨v,fun a => ?_,fun a b => ?_⟩
  · have h : g.tangentNorm y (D.gradient (u a) y) = ‖v a‖ := by
      change Real.sqrt (g.inner y _ _) = _
      rw [← he a,hL,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact h.symm.le.trans (hu.lip a y hy')
  rw [← hL,← hL,hJ,he,he]
  exact hgood a b

end SingleFrame

theorem tendsto_error {f g ε : ℕ → ℝ} {x : ℝ} (hg : Tendsto g atTop (𝓝 x))
    (he : Tendsto ε atTop (𝓝 0)) (h : ∀ᶠ i in atTop, |f i - g i| ≤ ε i) :
    Tendsto f atTop (𝓝 x) := by
  have ht : Tendsto (fun i => f i - g i) atTop (𝓝 0) :=
    squeeze_zero_norm' (h.mono fun i hi => by rw [Real.norm_eq_abs]; exact hi) he
  simpa only [sub_add_cancel,zero_add] using ht.add hg

variable {m n k : ℕ} {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
local notation "E" => EuclideanSpace ℝ (Fin k)
local notation "H" => EuclideanSpace ℂ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin k) ℝ
variable {L : PointedLimit (0 : EuclideanSpace ℝ (Fin k)) X p} (A : L.BorelInverse)
    (M : ∀ i, RicciModel m 0 (X i))
    (J : ∀ i, letI := (M i).charts
              letI := (M i).smooth
              ParallelComplexStructure (M i).D)

theorem common_sequence (hm : 0 < m) (hdim : m+1 = 2*n) :
    ∃ (ε : ℕ → ℝ) (u : ∀ i, Fin k → X i → ℝ) (C : ℕ → Fin k → Fin k → ℝ)
      (φ : ℕ → ℕ) (S : E →ₗᵢ[ℝ] H),
      Tendsto ε atTop (𝓝 0) ∧ (∀ i, 0 < ε i ∧ ε i ≤ 1/2) ∧
      (∀ᶠ i in atTop, letI := (M i).charts
                      letI := (M i).smooth
                      Frame (J i) (p i) (A.pull i) (ε i) (u i) (C i)) ∧
      StrictMono φ ∧ ∀ a b, Tendsto (fun i => C (φ i) a b) atTop
        (𝓝 ⟪Complex.I • S (e a),S (e b)⟫_ℝ) := by
  classical
  let _ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) (X i) := fun i => (M i).charts
  let _ : ∀ i, IsManifold (𝓡 (m+1)) ∞ (X i) := fun i => (M i).smooth
  obtain ⟨ε,u,C,he,he',hu⟩ := frame_sequence A M J hm
  let P (i : ℕ) (v : Fin k → H) := ∀ a b,
    |⟪v a,v b⟫_ℝ - (if a = b then 1 else 0)| ≤ ε i ∧
    |⟪Complex.I • v a,v b⟫_ℝ - C i a b| ≤ ε i
  let Q (i : ℕ) := Frame (J i) (p i) (A.pull i) (ε i) (u i) (C i)
  have hx (i) : ∃ v : Fin k → H, (∀ a, ‖v a‖ ≤ harmonicLip m) ∧ (Q i → P i v) := by
    by_cases h : Q i
    · obtain ⟨v,hv,hv'⟩ := Frame.columns (J i) h (he' i).2 hdim
      exact ⟨v,hv,fun _ => hv'⟩
    exact ⟨0,fun a => by simpa using (harmonicLip_pos m).le,fun h' => (h h').elim⟩
  choose v hv hp using hx
  obtain ⟨φ,hφ,S,hS⟩ := subseq_embedding v hv (fun a b =>
    tendsto_error tendsto_const_nhds he (hu.mono fun i hi => (hp i hi a b).1))
  refine ⟨ε,u,C,φ,S,he,he',hu,hφ,fun a b => ?_⟩
  apply tendsto_error (hS a b) (he.comp hφ.tendsto_atTop)
  filter_upwards [hφ.tendsto_atTop.eventually hu] with i hi
  rw [abs_sub_comm]
  exact (hp (φ i) hi a b).2

end KahlerRigidity.CheegerColding.MixedLimit
