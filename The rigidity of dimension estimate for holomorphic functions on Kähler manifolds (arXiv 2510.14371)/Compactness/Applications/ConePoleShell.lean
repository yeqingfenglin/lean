import Applications.ConePoleControl
import KahlerRigidity.DomainSupport
import KahlerRigidity.JetGerm

/-!
# A uniformly controlled sum of squared moduli on a shell

Only the real and imaginary parts need to extend smoothly beyond
the inner ball. The Cauchy–Riemann equations are used on that ball.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric PoincareMT PoincareMT.LeviCivitaData
open scoped Manifold ContDiff Topology Bundle NNReal

namespace CheegerColding.ConePotential

open KahlerRigidity KahlerRigidity.Liu KahlerRigidity.Liu.ParallelComplexStructure

variable {m n N : ℕ} {X : Type*} [MetricSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) X] [IsManifold (𝓡 (m+1)) ∞ X]
  {g : RiemannianMetric (m+1) X} {D : LeviCivitaData g} (K : ParallelComplexStructure D)

local notation "Iᵣ" => 𝓡 (m+1)
local notation "T" => TangentSpace (𝓡 (m+1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,Fin n → ℂ)

namespace ConePole

variable {q x : X} {R A B L ε : ℝ} {u v S : X → ℝ}

open UniformWeight

variable [ConnectedSpace X]

def slope (m : ℕ) (B : ℝ) : ℝ := 8 * ChengYau.C m * (|B| + 1)

theorem slope_pos (m : ℕ) (B : ℝ) : 0 < slope m B := by
  have := ChengYau.C_pos m
  unfold slope
  positivity

omit [ConnectedSpace X] in
private theorem gradient_equal (D : LeviCivitaData g)
    (h : u =ᶠ[𝓝 x] v) : D.gradient u x = D.gradient v x := by
  apply (g.inner_isInvertible x).injective
  ext w
  rw [D.inner_gradient,D.inner_gradient,Poincare.mvfderiv_eq_of_eventuallyEq h]

private theorem local_gradient (D : LeviCivitaData g)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : ∀ y w, 0 ≤ D.ricci y w w) (hR : 0 < R)
    (hu : ContMDiffOn Iᵣ IR ∞ u (ball q (R/2)))
    (hΔ : ∀ y ∈ ball q (R/2), D.laplacian u y = 0)
    (hB : ∀ y ∈ ball q (R/2), |u y| ≤ B) (hx : dist q x ≤ R/4) :
    g.tangentNorm x (D.gradient u x) ≤ slope m B / R := by
  have hs (y : X) (hy : (g.edist x y).toReal < 2*(R/8)) : y ∈ ball q (R/2) := by
    rw [← hd] at hy
    rw [mem_ball,dist_comm]
    linarith only [dist_triangle q x y,hx,hy]
  have h := ChengYau.gradient_le_of_abs_le D hm hc hb (p:=x)
    (by positivity : 0 < R/8) (by positivity : 0 < |B| + 1)
    (hu.mono (fun y hy => hs y hy))
    (fun y hy => hΔ y (hs y hy))
    (fun y hy => (hB y (hs y hy)).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (x:=x)
    (by rw [← hd,dist_self]; positivity)
  refine h.trans_eq ?_
  unfold slope
  ring

private theorem from_center (D : LeviCivitaData g)
    (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hR : 0 < R) (hL : 0 < L) (hu : ContMDiff Iᵣ IR ∞ u) (h₀ : u q = 0)
    (hg : ∀ y, dist q y ≤ R/4 → g.tangentNorm y (D.gradient u y) ≤ L/R)
    (hx : dist q x ≤ R/10) : |u x| ≤ L*(dist q x/R) := by
  have h := g.abs_sub_le_mul_toReal_edist_of_gradient_bound_closedBall hc hu q x
    (L:=⟨L/R,by positivity⟩) (fun y hy => hg y (by
      have hz : dist y q ≤ dist q x := by rw [hd y q,hd q x]; exact hy
      rw [dist_comm y] at hz
      linarith))
  rw [← hd,h₀,sub_zero] at h
  exact h.trans_eq (by change L/R*dist q x = _; ring)

variable [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ,Fin n → ℂ) 1 X]

theorem coordinate_control (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hR : 0 < R)
    {f : X → ℂ} (hf : MDifferentiableOn IC 𝓘(ℂ,ℂ) f (ball q (R/2)))
    (h₀ : f q = 0) (hB : ∀ y ∈ ball q (R/2), ‖f y‖ ≤ B) :
    ∃ S : X → ℝ, Control K q R (8*(slope m B)^2) S ∧
      ∀ y, dist q y ≤ R/4 → S y = ‖f y‖^2 := by
  let _ : ProperSpace X := proper_of_complete hc hd
  have hs : closedBall q (R/4) ⊆ ball q (R/2) := closedBall_subset_ball (by linarith)
  have hmem (y : X) (hy : dist q y ≤ R/4) : y ∈ closedBall q (R/4) :=
    mem_closedBall.mpr ((dist_comm _ _).trans_le hy)
  obtain ⟨hsm,hl⟩ := K.smooth_and_linear_on ha isOpen_ball hf
  obtain ⟨h₁,h₂⟩ := smooth_parts_on hsm
  obtain ⟨u,hu,_,eu⟩ := weight_extension isOpen_ball h₁ (isCompact_closedBall _ _) hs
  obtain ⟨v,hv,_,ev⟩ := weight_extension isOpen_ball h₂ (isCompact_closedBall _ _) hs
  have hu₀ : u q = 0 := by rw [(eu q (mem_closedBall_self (by positivity))).self_of_nhds]; simp [h₀]
  have hv₀ : v q = 0 := by rw [(ev q (mem_closedBall_self (by positivity))).self_of_nhds]; simp [h₀]
  have hcr := K.isCR_of_mvfderiv_on isOpen_ball hsm hl
  have hg (y : X) (hy : dist q y ≤ R/4) :
      g.tangentNorm y (D.gradient u y) ≤ slope m B/R ∧
      g.tangentNorm y (D.gradient v y) ≤ slope m B/R := by
    have hy' := hmem y hy
    rw [gradient_equal D (eu y hy'),gradient_equal D (ev y hy')]
    exact ⟨local_gradient D hm hc hd (K.ricci_nonneg hb) hR h₁
        (fun z hz => (harmonic_on K ha isOpen_ball hf hz).1)
        (fun z hz => (Complex.abs_re_le_norm _).trans (hB z hz)) hy,
      local_gradient D hm hc hd (K.ricci_nonneg hb) hR h₂
        (fun z hz => (harmonic_on K ha isOpen_ball hf hz).2)
        (fun z hz => (Complex.abs_im_le_norm _).trans (hB z hz)) hy⟩
  refine ⟨_,control_pair hu hv ?_ hg ?_ ?_,?_⟩
  · intro y hy
    exact ⟨from_center D hc hd hR (slope_pos m B) hu hu₀ (fun z hz => (hg z hz).1) hy,
      from_center D hc hd hR (slope_pos m B) hv hv₀ (fun z hz => (hg z hz).2) hy⟩
  · intro y hy w
    rw [Poincare.mvfderiv_eq_of_eventuallyEq (eu y (hmem y hy)),
      Poincare.mvfderiv_eq_of_eventuallyEq (ev y (hmem y hy))]
    exact hcr y (hs (hmem y hy)) w
  · intro y hy w
    rw [K.planeTrace_local (eu y (hmem y hy)),K.planeTrace_local (ev y (hmem y hy))]
    exact K.hessian_pair_on isOpen_ball h₁ h₂ hcr (hs (hmem y hy)) w
  · intro y hy
    rw [(eu y (hmem y hy)).self_of_nhds,(ev y (hmem y hy)).self_of_nhds,
      ← Complex.normSq_eq_norm_sq]
    rfl

def sumConstant (m N : ℕ) (B : ℝ) := (N:ℝ) * (8*(slope m B)^2)

theorem sumConstant_nonneg (m N : ℕ) (B : ℝ) : 0 ≤ sumConstant m N B := by
  unfold sumConstant
  positivity

theorem shell_control (ha : K.AtlasCompatible n)
    (hm : 0 < m) (hc : MetricComplete g) (hd : ∀ x y, dist x y = (g.edist x y).toReal)
    (hb : K.NonnegativeBisectional) (hR : 0 < R) (h : ShellFamily n q R N B) :
    ∃ S : X → ℝ, Control K q R (sumConstant m N B) S ∧
      ∀ y, R/10 ≤ dist q y → dist q y ≤ R/4 → 1 ≤ S y := by
  obtain ⟨F,hF,h₀,hB,hsep⟩ := h
  choose s hs he using fun j => coordinate_control K ha hm hc hd hb hR (hF j) (h₀ j) (hB j)
  refine ⟨_,control_sum hs,?_⟩
  intro y hlo hhi
  obtain ⟨j,hj⟩ := hsep y hlo hhi
  have h₁ : 1 ≤ s j y := by
    rw [he j y hhi]
    exact one_le_pow₀ hj
  exact h₁.trans (Finset.single_le_sum (f:=fun i => s i y)
    (fun i _ => (hs i).nonneg y) (Finset.mem_univ _))

end ConePole

end CheegerColding.ConePotential
