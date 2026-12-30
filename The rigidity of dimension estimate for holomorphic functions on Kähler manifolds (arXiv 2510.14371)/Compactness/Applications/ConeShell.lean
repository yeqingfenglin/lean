import Applications.ConeShellNet
import Applications.ConePotentialSharp

/-!
# Shell separation by induction on the codimension of a frame

An approximate real coordinate separates a point with a large
increment. If all increments are small, the radial potential supplies
one more coordinate at a uniformly comparable radius around that point.
After pulling separation back from this smaller shell, a uniform net
gives the finite family required for the induction.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle ENNReal InnerProductSpace

namespace CheegerColding.ConePotential

open KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

universe v
variable {m k : ℕ} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {q x : X} {R δ ε s a c : ℝ} {u : X → ℝ} {b : Fin k → X → ℝ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))




open KahlerRigidity

def ShellAtRank (n : ℕ) [ChartedSpace (Fin n → ℂ) X] (k : ℕ) : Prop :=
  ∃ (δ : ℝ) (N : ℕ) (B : ℝ), 0 < δ ∧ 0 < N ∧ 0 < B ∧
    ∀ (q : X) (R : ℝ), 0 < R → ∀ (u : X → ℝ) (b : Fin k → X → ℝ),
      Sharp K q R δ u → Frame D q R δ b → ShellFamily n q R N B

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X]

local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

variable [ConnectedSpace X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] in
theorem shell_top_rank (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal) : ShellAtRank K n (m+2) := by
  let k := (↑(m+2 : ℕ) : ℝ)
  have hk : 0 < k := by unfold k; positivity
  let δ := 1/(4*k*k)
  have hp : 0 < δ := by unfold δ; positivity
  have hs : k * (k * δ) < 1/2 := by
    unfold δ
    field_simp
    linarith
  refine ⟨δ,1,1,hp,one_pos,one_pos,fun q R hR u b _ hf => ?_⟩
  have h := hf.rank_le hc hd hR hs
  omega

omit [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X] in
private theorem large_increment {B η : ℝ} (hη : 0 < η) (hR : 0 < R)
    (hx : dist q x ≤ R/4) {b : X → ℝ} (hi : η*R < |b x - b q|)
    {f : X → ℂ} (hf : MDifferentiableOn Iₙ Iℂ f (ball q (R/2))) (hf₀ : f q = 0)
    (hB : ∀ y ∈ ball q (R/2), ‖f y‖ ≤ B)
    (ha : ∀ y ∈ ball q (R/3), |(f y).re - (b y - b q)/R| ≤ η/2) :
    ∃ F : X → ℂ, MDifferentiableOn Iₙ Iℂ F (ball q (R/2)) ∧ F q = 0 ∧
      (∀ y ∈ ball q (R/2), ‖F y‖ ≤ (2/η)*B) ∧ 1 ≤ ‖F x‖ := by
  refine ⟨fun y => ((2/η : ℝ):ℂ)*f y,mdifferentiableOn_const.mul hf,by simp [hf₀],
    fun y hy => ?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB y hy) (by positivity)
  have he := ha x (by rw [mem_ball,dist_comm]; linarith)
  have hi' : η < |(b x - b q)/R| := by
    rw [abs_div,abs_of_pos hR,lt_div_iff₀ hR]
    exact hi
  have hh := abs_sub_le ((b x - b q)/R) (f x).re 0
  rw [sub_zero,sub_zero,abs_sub_comm _ (f x).re] at hh
  have hn := Complex.abs_re_le_norm (f x)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ hη]
  linarith

theorem shell_rank_step (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hcoord : CoordinateApproximation K n) (hprom : ShellPromotion K n)
    (hnext : ShellAtRank K n (k+1)) : ShellAtRank K n k := by
  obtain ⟨ε,N,B,hε,_,hB,child⟩ := hnext
  obtain ⟨a,ha₀,ha₁,hstep⟩ := frame_step.{v} m ε hε
  obtain ⟨l,hl,hs⟩ := K.sharp_cone_scales_of_volume hm hdim hc hd hb hvol hε
  let c := min a (l*a)
  have hc' : 0 < c := by unfold c; positivity
  obtain ⟨η,hη,hframe⟩ := hstep c hc' (min_le_left _ _)
  obtain ⟨σ,B₁,hσ,hB₁,happ⟩ := hcoord (η/2) (by positivity)
  obtain ⟨B₂,hB₂,hprop⟩ := hprom c hc' N B hB
  let M := max ((2/η)*B₁) B₂
  have hM : 0 < M := hB₂.trans_le (le_max_right _ _)
  obtain ⟨j,hj,hfinite⟩ := shell_finite K ha hm hdim hc hd hb hM
  let δ := min η (min σ (1/1000))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδη : δ ≤ η := min_le_left _ _
  have hδσ : δ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ' : δ ≤ 1/1000 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,j,2*M,hδ,hj,by positivity,fun q R hR u b hu h => ?_⟩
  apply hfinite q R hR
  intro x hx hx'
  by_cases hi : ∀ i, |b i x - b i q| ≤ η*R
  · obtain ⟨s,⟨hs₁,hs₂⟩,w,hw⟩ := hs x (a*R) (by positivity)
    have hs' : c * R ≤ s := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le).trans ?_
      rwa [mul_assoc]
    have hfr := hframe hc hd (K.ricci_nonneg hb) hR (hu.weaken K hδη) (h.weaken hδη)
      hx hx' hi hs' hs₂
    have hchild := child x s ((mul_pos hc' hR).trans_le hs') w _ hw hfr
    have hsr : s ≤ R/12 := hs₂.trans (by nlinarith)
    obtain ⟨f,hf,h₀,hbnd,hx₁⟩ := hprop q R hR x s u (hu.weaken K hδ') hx hx' hs' hsr hchild
    exact ⟨f,hf,h₀,fun y hy => (hbnd y hy).trans (le_max_right _ _),hx₁⟩
  · push Not at hi
    obtain ⟨i,hi⟩ := hi
    obtain ⟨f,hf,h₀,hbnd,herr⟩ := happ q R hR b u (hu.weaken K hδσ) (h.weaken hδσ) i
    obtain ⟨F,hF,hF₀,hF₁,hFx⟩ := large_increment hη hR hx' hi hf h₀ hbnd herr
    exact ⟨F,hF,hF₀,fun y hy => (hF₁ y hy).trans (le_max_left _ _),hFx⟩

theorem shell_family (ha : K.AtlasCompatible n) (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hcoord : CoordinateApproximation K n) (hprom : ShellPromotion K n) :
    ∃ (δ : ℝ) (N : ℕ) (B : ℝ), 0 < δ ∧ 0 < N ∧ 0 < B ∧
      ∀ (q : X) (R : ℝ), 0 < R → ∀ u, Sharp K q R δ u → ShellFamily n q R N B := by
  have h (j : ℕ) : ∀ k, k+j = m+2 → ShellAtRank K n k := by
    induction j with
    | zero =>
      intro k hk
      simp only [Nat.add_zero] at hk
      subst k
      exact shell_top_rank K hc hd
    | succ j ih =>
      intro k hk
      exact shell_rank_step K ha hm hdim hc hd hb hvol hcoord hprom (ih (k+1) (by omega))
  obtain ⟨δ,N,B,hδ,hN,hB,hs⟩ := h (m+2) 0 (by omega)
  exact ⟨δ,N,B,hδ,hN,hB,fun q R hR u hu =>
    hs q R hR u _ hu (Frame.empty D q R δ (fun _ _ => 0))⟩

end CheegerColding.ConePotential
