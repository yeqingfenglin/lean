import KahlerRigidity.WeightedHolomorphic

/-!
# A nonvanishing weighted section on each regular sheet

Retain a single approximant before taking the limiting interpolation.
Its weighted square is integrable outside a compact set, and it is
nonzero at the selected point.
-/

noncomputable section
set_option autoImplicit false

open PoincareMT Set Filter Real
open scoped Manifold ContDiff Bundle Topology

namespace KahlerRigidity.Liu.ParallelComplexStructure

open CheegerColding UniformWeight MeasureTheory

variable {m n d : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)
  {p : X} {f : X → ℂ}

local notation "Iᵣ" => 𝓡 (m+1)
local notation "Iₙ" => 𝓘(ℂ, Fin n → ℂ)
local notation "E" => (Fin n → ℂ)

theorem regular_sheet_integrable
    (ha : K.AtlasCompatible n) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional)
    (hsize : (n-1+d).choose d + 1 ≤ Module.finrank ℂ (O n p d))
    (B : GrowthFieldGenerators n d p) {x : X} (hx : x ∈ HolomorphicImage.regular B.f) :
    ∃ H ∈ O n p (d*(n+2)-n), H x ≠ 0 ∧
      ∃ (ψ : X → ℂ) (w : E → ℝ), HasCompactSupport ψ ∧ Continuous w ∧
        (∀ z, 0 < w z) ∧ Integrable (fun y => ‖(H-ψ) y‖^2 * w (B.f y)) g.volumeMeasure := by
  let _ := proper_of_complete hc hd
  let _ := g.volumeMeasure_isLocallyFinite
  obtain ⟨ψ,hs⟩ := sheet_data K ha hdim B hx
  obtain ⟨M,hM,hbound⟩ := hs.estimate
  have hH (r : ℝ) (hr : 0 < r) := K.holomorphic_weighted_approximation ha hdim hc hd hb
    (hs.regularity (r^2) (by positivity)) hs.smooth hs.compact hM
    (hbound (r^2) (by positivity))
  choose! H hhol herr using hH
  let u := fun z => (ψ z : ℂ)
  have hu : Continuous u := Complex.continuous_ofReal.comp hs.smooth.continuous
  have hu' : HasCompactSupport u := by
    refine HasCompactSupport.of_support_subset_isCompact hs.compact
      (fun z hz => subset_tsupport ψ ?_)
    exact fun he => hz (by simp [u,he])
  have he : u =ᶠ[𝓝 x] fun _ => (1 : ℂ) := hs.one.mono fun z hz => by simp [u,hz]
  let L := g.volumeMeasure.real (tsupport ψ) * M
  have hL : 0 ≤ L := mul_nonneg measureReal_nonneg hM
  have hm := K.holomorphic_mean_bound ha hdim hc hd hb hsize
  have hf : ContMDiff Iᵣ 𝓘(ℝ,E) ∞ B.f :=
    contMDiff_pi_space.mpr fun j => (K.smooth_and_linear ha (B.coordinates j).1).1
  have hlim : Tendsto (fun r => H r x) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    apply tendsto_on_fiber hm (fun v hv => (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) v from hv).continuous)
      (rfl : B.f x = B.f x) (smooth_control hd x (hf x)) hu he hL
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨hhol r hr,herr r hr⟩
  have hsel : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 ∧ H r x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
      hlim.eventually_ne one_ne_zero] with r hr hr' hne
    exact ⟨hr,hr',hne⟩
  obtain ⟨r,hr,hr',hne⟩ := hsel.exists
  obtain ⟨N,hN,h⟩ := potential_growth
    (fun j => (mem_growthSpace.mp (B.coordinates j)).2) (B.f x) (n+1)
  have hN' := h (r^2) (sq_pos_of_pos hr) (pow_le_one₀ hr.le hr'.le)
  rw [mul_assoc] at hN'
  have hg : H r ∈ O n p (d*(n+2)-n) :=
    mem_growthSpace.mpr ⟨hhol r hr,polynomial_of_weighted hm (hhol r hr)
      (show MDifferentiable Iₙ 𝓘(ℂ,ℂ) (H r) from hhol r hr).continuous
      hu hu' (herr r hr) hL hN hN'⟩
  let S := fun z : E => squareSum (z-B.f x)
  let w := fun z : E => ((1+S z)*(r^2+S z)^(n+1))⁻¹
  have hp (z : E) : 0 < (1+S z)*(r^2+S z)^(n+1) := by
    have h' : 0 ≤ S z := squareSum_nonneg _
    positivity
  have hS : Continuous S := by unfold S squareSum; fun_prop
  have hw : Continuous w := (show Continuous (fun z : E => (1+S z)*(r^2+S z)^(n+1)) by
    fun_prop).inv₀ (fun z => (hp z).ne')
  refine ⟨H r,hg,hne,u,w,hu',hw,fun z => inv_pos.mpr (hp z),?_⟩
  have he' (z) : w (B.f z) = exp (-potential (shift B.f (B.f x)) (n+1) (r^2) z) := by
    rw [Real.exp_neg,exp_potential _ (sq_pos_of_pos hr)]
    rfl
  simp only [he']
  exact (herr r hr).1

end KahlerRigidity.Liu.ParallelComplexStructure
