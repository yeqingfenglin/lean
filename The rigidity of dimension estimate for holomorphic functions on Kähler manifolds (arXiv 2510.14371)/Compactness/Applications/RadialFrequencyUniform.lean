import Applications.RadialFrequencyBound
import Applications.RadialFrequencyGradient

/-!
# Uniform asymptotic homogeneity on a family

The growth comparison is required at each fixed scale, simultaneously
for the family. The two components of a holomorphic function can use
the same scalar estimate and the same radial potential.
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

variable [ConnectedSpace X] {α : ℝ} {E : Set (X → ℂ)}

theorem scalar_large (K : ParallelComplexStructure D)
    (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hv : VolumeControl g p V)
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hsc : ∀ t : ℝ, 0 < t → ∀ᶠ R : ℝ in atTop,
      ∀ f ∈ E, maxModulus p f (t*R) ≤ 2 * t^α * maxModulus p f R) :
    OnLargeScale K p (fun R u => ∀ f ∈ E, Continuous f → ∀ w : X → ℝ,
      ContMDiff Iᵣ I₀ ∞ w → (∀ x, D.laplacian w x = 0) → (∀ x, |w x| ≤ ‖f x‖) →
      MeanBound g.volumeMeasure (ball p R) (defect D u w α)
        (ε * maxModulus p f R ^ 2)) := by
  let _ : ProperSpace X := KahlerRigidity.Liu.proper_of_complete hc hd
  have hV := hv.pos
  obtain ⟨S⟩ := slab_nonempty (β:=((m+1:ℕ):ℝ)+2*α) (C:=heightCost (m+1) V α)
    (by positivity) (by unfold heightCost; positivity) hε
  obtain ⟨C,hC,hw⟩ := profile_bound
  have ha := S.positive
  have hb' : 0 < S.b := lt_trans (by norm_num) S.right
  filter_upwards [eventually_gt_atTop (3*S.b)] with L hL
  have hL' : 0 < L := lt_trans (by positivity) hL
  have hQ := sizeFactor_pos m hL' α
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ*L^2 ≤ S.a^2 ∧ δ*L^2 ≤ 1/2 :=
    (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from self_mem_nhdsWithin).and
      ((eventually_small (by fun_prop) (by simp) (by positivity)).and
        (eventually_small (by fun_prop) (by simp) (by positivity)))
  filter_upwards [hsmall,cost_limit S.error (m+1) S.a S.b L C (sizeFactor m L α) α V]
    with δ hδ he
  filter_upwards [eventually_gt_atTop (0:ℝ),hsc (3*S.a) (by positivity),
    hsc (3*S.b) (by positivity),hsc (2*L) (by positivity)] with R hR h₁ h₂ h₃ u hu f hF hf
      w h₀ hh hdom
  have hM : 0 ≤ maxModulus p f R :=
    (norm_nonneg _).trans ((maxModulus_spec p hf hR).2 p (by simpa using hR.le))
  have hbound (t : ℝ) (ht : 0 < t)
      (h : maxModulus p f (t*R) ≤ 2*t^α*maxModulus p f R) (x : X)
      (hx : x ∈ ball p (t*R)) : |w x| ≤ 2*t^α*maxModulus p f R :=
    (hdom x).trans (((maxModulus_spec p hf (mul_pos ht hR)).2 x
      ((dist_comm _ _).trans_le (mem_ball.mp hx).le)).trans h)
  obtain ⟨hs,hg⟩ := outer_bound K hm hc hd hb hR hL' hM h₀ hh
    (hbound _ (by positivity : 0 < 2*L) (h₃ f hF))
  exact scalar_bound hv S hu hR hL hδ.1 hδ.2.1 hδ.2.2 hC hw hQ he.1 he.2 h₀ hh
    (hbound _ (by positivity : 0 < 3*S.a) (h₁ f hF))
    (hbound _ (by positivity : 0 < 3*S.b) (h₂ f hF)) hs hg

def eulerError (D : LeviCivitaData g) (u : X → ℝ) (f : X → ℂ) (α : ℝ) (x : X) : ℝ :=
  ‖mvfderiv Iᵣ f x (D.gradient u x) - (α:ℂ)*f x‖^2

open private mvfderiv_part from KahlerRigidity.LiuPluriharmonic

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem error_eq (D : LeviCivitaData g) (u : X → ℝ) {f : X → ℂ}
    (hf : ContMDiff Iᵣ 𝓘(ℝ,ℂ) ∞ f) (α : ℝ) :
    eulerError D u f α = fun x =>
      defect D u (fun x => (f x).re) α x + defect D u (fun x => (f x).im) α x := by
  funext x
  have h₁ : mvfderiv Iᵣ (fun y => (f y).re) x (D.gradient u x) =
      (mvfderiv Iᵣ f x (D.gradient u x)).re :=
    mvfderiv_part (hf x) Complex.reCLM _
  have h₂ : mvfderiv Iᵣ (fun y => (f y).im) x (D.gradient u x) =
      (mvfderiv Iᵣ f x (D.gradient u x)).im :=
    mvfderiv_part (hf x) Complex.imCLM _
  unfold eulerError defect pairing
  rw [D.inner_gradient,D.inner_gradient,h₁,h₂,←Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,sq]

variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem complex_large (K : ParallelComplexStructure D)
    (ha : K.AtlasCompatible n) (hm : 0 < m) (hc : MetricComplete g)
    (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hv : VolumeControl g p V)
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hhol : ∀ f ∈ E, MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ,ℂ) f)
    (hsc : ∀ t : ℝ, 0 < t → ∀ᶠ R : ℝ in atTop,
      ∀ f ∈ E, maxModulus p f (t*R) ≤ 2 * t^α * maxModulus p f R) :
    OnLargeScale K p (fun R u => ∀ f ∈ E,
      MeanBound g.volumeMeasure (ball p R) (eulerError D u f α)
        (ε * maxModulus p f R ^ 2)) := by
  filter_upwards [scalar_large K hm hc hd hb hv hα (half_pos hε) hsc] with L hL
  filter_upwards [hL] with δ hδ
  filter_upwards [hδ] with R hR u hu f hf
  obtain ⟨hs,hl⟩ := K.smooth_and_linear ha (hhol f hf)
  obtain ⟨hu',hv'⟩ := ParallelComplexStructure.smooth_parts hs
  have hΔ := K.laplacian_pair hu' hv' (K.isCR_of_mvfderiv hs hl)
  have hw := hR u hu f hf hs.continuous
  have h₁ := hw _ hu' (fun x => (hΔ x).1) (fun _ => Complex.abs_re_le_norm _)
  have h₂ := hw _ hv' (fun x => (hΔ x).2) (fun _ => Complex.abs_im_le_norm _)
  rw [error_eq D u hs]
  exact (h₁.add h₂).weaken (le_of_eq (by ring))

end CheegerColding.RadialFrequency
