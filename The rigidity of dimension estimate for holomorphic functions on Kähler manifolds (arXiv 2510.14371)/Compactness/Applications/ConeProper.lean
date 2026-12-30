import Applications.ConeProperBasic
import Applications.ConeProperSeparate
import Applications.ConePoleScales
import KahlerRigidity.LiuApplications

/-!
# Separation at infinity and a proper holomorphic map

The exponent and the two separation constants are fixed before choosing
the ratio of the two balls. Their construction requires only the local
and global weighted approximation theorems.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric MeasureTheory PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal ENNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "TX" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)


open ConePole AtInfinity GrowthApproximation

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X]

theorem scale_separation_of_solve (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hball : BallSolve K n) (hglobal : GlobalSolve K n) (p : X) :
    ∃ d : ℕ, ScaleSeparation (holomorphicAlgebra n) p d := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨Z,hZ,hsolve⟩ := hglobal
  obtain ⟨_,V,_,hV,_,hvol'⟩ := cone_volume_bounds K hdim hc hd hb hvol
  obtain ⟨H,hH,hmv⟩ := local_shell_mean K ha hm hdim hc hd hb hvol
  have hmean : LocalMean n g.volumeMeasure H := by
    intro y r hr F hF hi
    exact hmv y r hr F hF hi y (by rw [dist_self]; positivity)
  obtain ⟨b,C,hb',hC,hpole⟩ := shell_poles_of_solve K ha hm hdim hc hd hb hvol hball
  let c := b/12
  have hc' : 0 < c := by unfold c; positivity
  have hP := loss_pos hZ hV hc'
  obtain ⟨A,hA,hA',hgap⟩ :=
    choose_coefficient n (16*(1 + polePower n * C/c^2)) hH hP
  let E := loss Z V c * Real.exp (-(14*A/10000))
  have hE : 0 < E := mul_pos hP (Real.exp_pos _)
  obtain ⟨t,ht,ht',htest⟩ := choose_parameter n hH hE (A * Real.log 4) hc' hC
  obtain ⟨d,hdegree⟩ := exists_nat_gt A
  refine ⟨d,growthBound n d H E V,1/2,growthBound_pos _ _ _ _ _,by norm_num,?_⟩
  intro T hT
  obtain ⟨R₀,hlarge⟩ := eventually_atTop.mp
    (log_weight_exists K hm hdim hc hd hb hvol p (show 1 < 2*T by linarith))
  refine ⟨max 1 R₀,?_⟩
  intro x hx
  let R := dist p x
  have hR : 0 < R := zero_lt_one.trans_le (le_of_max_le_left hx)
  obtain ⟨w,hw⟩ := hlarge R (le_of_max_le_right hx)
  obtain ⟨s,hs,L,hL⟩ := hpole x (R/12) (by positivity)
  have hs₀ : c*R ≤ s := by unfold c; linarith only [hs.1]
  obtain ⟨hℓ,hl,h₀,h₁,htr⟩ := hL t ht
  obtain ⟨χ,hχ⟩ := cutoff_exists K hc hd hb x ((mul_pos hc' hR).trans_le hs₀)
  have hcomp : HasCompactSupport χ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (cutoff_support hχ)
  obtain ⟨hφ,hpos,hgrad⟩ := combined_positive hw hR rfl hc' hs₀ hs.2 hC hA hA'
    hℓ h₀ htr hχ
  obtain ⟨f,hf,hi,he⟩ := hsolve R hR χ (combined n A w (L t)) hχ.smooth hcomp hφ hpos hgrad
  have htrans := combined_transition (n:=n) hw hR rfl hs.2 hA h₀
  have he' := global_cost hχ hZ hc' hR hs₀ hs.2 (hvol' x R hR) hφ htrans hf hi he
  exact ⟨f,hf,separate hw hR hT rfl hc' hs₀ hs.2 hH hmean hV (hvol' p)
    hE hA hdegree.le hC ht ht' hgap htest hχ hl h₁ he'⟩

omit [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) 1 X] [ConnectedSpace X] in
theorem noncompact_of_volume (hdim : m+1 = 2*n)
    (hvol : MaximalVolumeGrowth g.volumeMeasure n) : NoncompactSpace X := by
  let _ := g.volumeMeasure_isLocallyFinite
  apply not_compactSpace_iff.mp
  intro hcompact
  let _ : CompactSpace X := hcompact
  obtain ⟨q,c,hc',hlo⟩ := hvol
  let M := g.volumeMeasure.real univ
  let r := max 1 (M/c + 1)
  have hr : 1 ≤ r := le_max_left _ _
  have hr' := zero_lt_one.trans_le hr
  have h₁ : M/c < r := (lt_add_one _).trans_le (le_max_right _ _)
  have h₂ : c * r^(2*n) ≤ M := (hlo r hr').trans
    (measureReal_mono (subset_univ _) isCompact_univ.measure_lt_top.ne)
  have h₃ := mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by omega : 2*n ≠ 0)) hc'.le
  exact (not_le.mpr ((div_lt_iff₀ hc').mp h₁)) ((mul_comm _ _).trans_le (h₃.trans h₂))

/-- A finite tuple of holomorphic functions of one fixed polynomial
growth degree gives a proper map and a linear distance lower bound. -/
theorem proper_holomorphic_of_solve (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hdim : m+1 = 2*n)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hvol : MaximalVolumeGrowth g.volumeMeasure n)
    (hball : BallSolve K n) (hglobal : GlobalSolve K n) (p : X) :
    ∃ (d k : ℕ) (F : X → Fin k → ℂ), (∀ j, (fun x => F x j) ∈ O n p d) ∧
      IsProperMap F ∧ ∃ C R : ℝ, 0 ≤ C ∧ ∀ x, dist p x ≤ max R (C * ‖F x‖) := by
  let _ : ProperSpace X := proper_of_complete hc hd
  obtain ⟨d,h⟩ := scale_separation_of_solve K ha hm hdim hc hd hb hvol hball hglobal p
  let _ := g.volumeMeasure_isLocallyFinite
  have hnc : NoncompactSpace X := noncompact_of_volume hdim hvol
  obtain ⟨ht,hg⟩ := K.estimates ha hm hc hd hb
  exact ⟨d,proper_holomorphic h hg ht⟩

end CheegerColding.ConePotential
