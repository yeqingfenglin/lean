import KahlerRigidity.CurveUniformizationHarmonic

/-!
# Perron envelopes on complex curves

Harmonic replacements on coordinate disks apply also when the unknown
function is corrected in each chart by a continuous local weight whose
changes are harmonic.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Filter Set Metric InnerProductSpace
open scoped Manifold Topology

namespace KahlerRigidity.Liu.Curve

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin 1 → ℂ) X]
    {u v : X → ℝ} {x : X} {K Ω : Set X} {W : X → X → ℝ}

structure PerronLower (K Ω : Set X) (W : X → X → ℝ) (u : X → ℝ) : Prop where
  continuous : ContinuousOn u K
  boundary : ∀ z ∈ K, z ∉ Ω → u z ≤ 0
  support : ∀ z ∈ Ω, LowerGerm (u + W z) z

/-- The local additive correction may vary with the chart, provided
that its changes are harmonic. -/
def CompatibleWeights (Ω : Set X) (W : X → X → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, ContinuousAt (W x) y ∧ HarmonicGerm (W x - W y) y

theorem PerronLower.max (hu : PerronLower K Ω W u) (hv : PerronLower K Ω W v) :
    PerronLower K Ω W (fun z => max (u z) (v z)) := by
  refine ⟨hu.continuous.sup hv.continuous,fun z hz h =>
    max_le (hu.boundary z hz h) (hv.boundary z hz h),fun z hz => ?_⟩
  have h := (hu.support z hz).max (hv.support z hz)
  exact h.congr (Eventually.of_forall fun y => max_add_add_right _ _ _ |>.symm)

variable [ConnectedSpace X] [NoncompactSpace X]
    [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 X]


/-- Replace a lower solution by its harmonic lifting on a disk. -/
theorem PerronLower.replace (hu : PerronLower K Ω W u)
    (hK : IsClosed K) (hsub : Ω ⊆ K) (c : Centered x) {R : ℝ}
    (hR : closedBall 0 R ⊆ c.e.target)
    (hD : ∀ y ∈ c.e.symm '' closedBall 0 R,
      y ∈ Ω ∧ ContinuousAt (W x) y ∧ HarmonicGerm (W x - W y) y) :
    ∃ v, PerronLower K Ω W v ∧ (∀ y, u y ≤ v y) ∧
      HarmonicOnNhd ((v + W x) ∘ c.e.symm) (ball 0 R) := by
  classical
  let D := c.e.symm '' closedBall 0 R
  let V := c.e.symm '' ball 0 R
  have hc : IsCompact D := c.compact_disk hR
  have ho : IsOpen V := c.open_disk hR
  have hVD : V ⊆ D := image_mono ball_subset_closedBall
  have hDK : D ⊆ K := fun y hy => hsub (hD y hy).1
  have hsrc : D ⊆ c.e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.e.map_target (hR hz)
  have hm : MapsTo c.e D (closedBall 0 R) := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [c.e.right_inv (hR hz)]
  have hm' : MapsTo c.e V (ball 0 R) := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [c.e.right_inv (hR (ball_subset_closedBall hz))]
  let U := (u + W x) ∘ c.e.symm
  have hW : ContinuousOn (W x) D := fun z hz => (hD z hz).2.1.continuousWithinAt
  have hcU : ContinuousOn U (sphere 0 R) := by
    refine (((hu.continuous.mono hDK).add hW).comp
      (c.e.continuousOn_symm.mono (sphere_subset_closedBall.trans hR)) ?_)
    exact fun z hz => mem_image_of_mem _ (sphere_subset_closedBall hz)
  let H := Disk.fill R U ∘ c.e
  have hH : ContinuousOn H D :=
    (Disk.fill_continuous hcU).comp (c.e.continuousOn.mono hsrc) hm
  have hh (y : X) (hy : y ∈ V) : HarmonicGerm H y :=
    harmonic_pull c (hsrc (hVD hy)) (Disk.fill_harmonic hcU _ (hm' hy))
  have he (y : X) (hy : y ∈ D) (hn : y ∉ V) : H y = u y + W x y := by
    have hs : c.e y ∈ sphere (0:ℂ) R := by
      apply mem_sphere.mpr
      refine (mem_closedBall.mp (hm hy)).eq_or_lt.resolve_right ?_
      exact fun h => hn ⟨c.e y,mem_ball.mpr h,c.e.left_inv (hsrc hy)⟩
    unfold H
    rw [Function.comp_apply, Disk.fill_boundary hs]
    simp [U,c.e.left_inv (hsrc hy)]
  have hle (y : X) (hy : y ∈ D) : u y + W x y ≤ H y := by
    have h : ∀ z ∈ D, 0 < ((u + W x) - H) z → D ∈ 𝓝 z ∧ LowerGerm ((u + W x) - H) z := by
      intro z hz he'
      have hz' : z ∈ V := by
        by_contra hn
        exact he'.ne (sub_eq_zero.mpr (he z hz hn).symm).symm
      refine ⟨mem_of_superset (ho.mem_nhds hz') hVD, LowerGerm.sub ?_ (hh z hz')⟩
      have hv := (hu.support z (hD z hz).1).add (hD z hz).2.2
      refine hv.congr (Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    exact sub_nonpos.mp (lower_le_on_compact hc
      (((hu.continuous.mono hDK).add hW).sub hH) h hy)
  let v := D.piecewise (H-W x) u
  have hvin (y : X) (hy : y ∈ D) : v y = H y - W x y := piecewise_eq_of_mem _ _ _ hy
  have hvout (y : X) (hy : y ∉ V) : v y = u y := by
    by_cases hd : y ∈ D
    · rw [hvin y hd,he y hd hy,add_sub_cancel_right]
    exact piecewise_eq_of_notMem _ _ _ hd
  have huv (y : X) : u y ≤ v y := by
    by_cases hy : y ∈ D
    · rw [hvin y hy]
      exact le_sub_iff_add_le.mpr (hle y hy)
    exact (hvout _ (fun h => hy (hVD h))).ge
  refine ⟨v,⟨?_,?_,?_⟩,huv,?_⟩
  · have h₁ : ContinuousOn v D := (hH.sub hW).congr (fun z hz => hvin z hz)
    have h₂ : ContinuousOn v (K ∩ Vᶜ) :=
      (hu.continuous.mono inter_subset_left).congr (fun z hz => hvout z hz.2)
    refine (h₁.union_of_isClosed h₂ hc.isClosed (hK.inter ho.isClosed_compl)).mono ?_
    intro z hz
    by_cases h : z ∈ V
    · exact Or.inl (hVD h)
    exact Or.inr ⟨hz,h⟩
  · intro z hz h
    rw [hvout z (fun h' => h (hD z (hVD h')).1)]
    exact hu.boundary z hz h
  · intro z hz
    by_cases h : z ∈ V
    · refine ((hh z h).sub (hD z (hVD h)).2.2).lower.congr ?_
      filter_upwards [ho.mem_nhds h] with y hy
      simp only [Pi.add_apply,Pi.sub_apply,hvin y (hVD hy)]
      ring
    exact (hu.support z hz).support (congrArg (· + W z z) (hvout z h))
      (Eventually.of_forall (fun y => add_le_add_left (huv y) _))
  intro z hz
  refine (harmonicAt_congr_nhds ?_).mpr (Disk.fill_harmonic hcU z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  have hd := ball_subset_closedBall hy
  simp [hvin _ (mem_image_of_mem c.e.symm hd), H, c.e.right_inv (hR hd)]

/-- Values attained by the lower solutions at a fixed point. -/
def values (K Ω : Set X) (W : X → X → ℝ) (x : X) : Set ℝ :=
  {a | ∃ u, PerronLower K Ω W u ∧ u x = a}

def envelope (K Ω : Set X) (W : X → X → ℝ) (x : X) : ℝ :=
  sSup (values K Ω W x)

/-- Perron's construction with zero boundary majorant and local harmonic
corrections. Two disk replacements and the Harnack inequality upgrade
approximation at the center to uniform approximation on a smaller disk. -/
theorem envelope_harmonic (hK : IsClosed K) (hΩ : IsOpen Ω) (hsub : Ω ⊆ K)
    (hw : CompatibleWeights Ω W) (hne : ∃ u, PerronLower K Ω W u)
    (hbound : ∀ z ∈ Ω, BddAbove (values K Ω W z)) (hx : x ∈ Ω) :
    HarmonicGerm (envelope K Ω W + W x) x := by
  let c := centered x
  obtain ⟨R,hr,hR,hD⟩ := c.small_disk (inter_mem (hΩ.mem_nhds hx) (hw x hx))
  let E := envelope K Ω W
  have hmajor (z : X) (hz : z ∈ Ω) (u : X → ℝ) (hu : PerronLower K Ω W u) :
      u z ≤ E z := le_csSup (hbound z hz) ⟨u,hu,rfl⟩
  have hnonempty (z : X) : (values K Ω W z).Nonempty := by
    obtain ⟨u,hu⟩ := hne
    exact ⟨u z,u,hu,rfl⟩
  apply c.of_center
  apply Disk.harmonic_of_approx (R:=(R/2)/2) _ 0 (mem_ball_self (by positivity))
  intro ε hε
  obtain ⟨a,⟨u,hu,rfl⟩,hu'⟩ := exists_lt_of_lt_csSup (hnonempty x)
    (show E x - ε/3 < E x by linarith)
  obtain ⟨v,hv,huv,hh⟩ := hu.replace hK hsub c hR (fun _ hy => hD hy)
  have hhalf : closedBall (0:ℂ) (R/2) ⊆ ball (0:ℂ) R := closedBall_subset_ball (by linarith)
  refine ⟨(v+W x) ∘ c.e.symm,hh.mono (closedBall_subset_ball (by linarith)),?_⟩
  intro z hz
  have hmem : c.e.symm z ∈ Ω := (hD
    (mem_image_of_mem _ (ball_subset_closedBall (hhalf
      (closedBall_subset_closedBall (by linarith : R/2/2 ≤ R/2) hz))))).1
  change |(E (c.e.symm z) + W x (c.e.symm z)) - (v (c.e.symm z) + W x (c.e.symm z))| ≤ ε
  rw [add_sub_add_right_eq_sub, abs_of_nonneg (sub_nonneg.mpr (hmajor _ hmem _ hv)),
    sub_le_iff_le_add]
  apply csSup_le (hnonempty _)
  rintro _ ⟨w,hw',rfl⟩
  obtain ⟨B,hB',hB,hBh⟩ := (hv.max hw').replace hK hsub c hR (fun _ hy => hD hy)
  have hpos : ∀ t ∈ closedBall (0:ℂ) (R/2),
      0 ≤ (((B+W x) ∘ c.e.symm) - ((v+W x) ∘ c.e.symm)) t :=
    fun t _ => sub_nonneg.mpr (add_le_add_left ((le_max_left _ _).trans (hB _)) _)
  have h := Disk.harnack_half (half_pos hr) ((hBh.mono hhalf).sub (hh.mono hhalf)) hpos hz
  simp only [Pi.sub_apply,Function.comp_apply,Pi.add_apply,
    add_sub_add_right_eq_sub,c.symm_zero] at h
  linarith only [h,hmajor _ hx _ hB',huv x,hu',(le_max_right _ _).trans (hB (c.e.symm z))]

end KahlerRigidity.Liu.Curve
