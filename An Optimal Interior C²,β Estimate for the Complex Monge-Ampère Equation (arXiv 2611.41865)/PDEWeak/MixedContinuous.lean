import PDEWeak.PullbackTests
import PDEWeak.GreenSphere
import PDEWeak.SphereTests

/-!
# The averaged mixed trace inequality for continuous densities

Freeze the density root from below on small ellipsoids, uniformly over
the closed Green ball. Upper tests give a corrected spherical inequality
in each ellipsoid. The same inequality holds for the averaged potential
by Fubini. The radial flux identity then recovers the mixed trace at the
centre of the Green ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
open Metric Filter Set Laplacian InteriorCMA
open scoped Topology ComplexOrder
open PshLines.FirstPass (ComplexModel)
open PshLines.FirstPass.MongeAmpere (complexHessian)

noncomputable section
namespace PDEWeak
variable {n : ℕ}
local notation "X" => ComplexModel n

private theorem uniform_ellipsoids {o z : X} {t ε : ℝ} {g : X → ℝ}
    (hg : Continuous g) (hz : closedBall z t ⊆ ball o 2)
    (A : X ≃L[ℝ] X) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall z t, ∀ x ∈ closedBall (0:X) δ,
      p + A x ∈ ball o 2 ∧ g p - ε < g (p + A x) := by
  let F (w : X × X) := w.1 + A w.2
  let V := {w : X × X | F w ∈ ball o 2 ∧ g w.1 - ε < g (F w)}
  have hF : Continuous F := by unfold F; fun_prop
  have hV : IsOpen V := (isOpen_ball.preimage hF).inter
    (isOpen_lt ((hg.comp continuous_fst).sub continuous_const) (hg.comp hF))
  have hsub : closedBall z t ×ˢ ({0} : Set X) ⊆ V := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hx' : x = 0 := hx
    simp only [V,mem_ofPred_eq,F,hx',map_zero,add_zero]
    exact ⟨hz hp,sub_lt_self _ hε⟩
  obtain ⟨U,W,_,hW,hU,h0,hUW⟩ := generalized_tube_lemma
    (isCompact_closedBall z t) isCompact_singleton hV hsub
  obtain ⟨δ,hδ,hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hW.mem_nhds (h0 (mem_singleton _)))
  exact ⟨δ,hδ,fun p hp x hx => hUW (a := (p,x)) ⟨hU hp,hδW hx⟩⟩

private theorem sphere_germ {v w : X → ℝ} (h : v =ᶠ[𝓝 0] w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → sphereMean v r 0 = sphereMean w r 0 := by
  obtain ⟨δ,hδ,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro r hr hrd
  unfold sphereMean
  congr 1
  funext y
  have hnorm : ‖r • (y:X)‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,mem_sphere_zero_iff_norm.mp y.property,mul_one]
  have hev (x : X) (hx : ‖x‖ = r) : v x = w x := he
    (mem_closedBall.mpr (by rwa [dist_zero_right,hx]))
  rw [hev (0 + r • (y:X)) (by simpa using hnorm),hev (0 - r • (y:X)) (by simpa using hnorm)]

/-- No lower bound on f is needed beyond the almost everywhere
nonnegativity in the weak equation. -/
theorem BTSolution.mixed_continuous {o : X} {u f : X → ℝ}
    (h : BTSolution (interiorBall o) u f) (hn : 0 < n) (hu : Continuous u)
    (hd : ContDiffOn ℝ 1 u (ball o 2)) (hf : Continuous f) :
    MixedEstimate o u (root f) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg : Continuous (root f) := hf.rpow_const (fun _ => Or.inr (by positivity))
  intro t ht z hz M hM hdet
  obtain ⟨A,hA⟩ := mixed_coordinates M hM
  obtain ⟨v,hv,he⟩ := local_green_two hd ht hz
  let w (x : X) := v (z + A x)
  have hw : ContDiff ℝ 2 w := hv.comp (contDiff_const.add A.contDiff)
  have he' : (fun x => green u t (z + A x)) =ᶠ[𝓝 0] w := by
    have hc : Continuous (fun x => z + A x) := continuous_const.add A.continuous
    exact he.comp_tendsto (by simpa using hc.tendsto 0)
  obtain ⟨ρ,hρ,hs⟩ := sphere_germ he'
  have hw0 : w 0 = green u t z := by simp [w,he.eq_of_nhds]
  have htrace : Δ w 0 = 4 * (M * averageHessian u t z).trace.re := by
    have hvH : complexHessian (green u t) z = complexHessian v z := by
      rw [← complexPart_eq,← complexPart_eq,he.fderiv.fderiv_eq]
    unfold w averageHessian
    rw [hA v z 0 hv.contDiffAt, map_zero, add_zero, hvH]
  have hav (ε : ℝ) (hε : 0 < ε) :
      4 * (n:ℝ) * (green (root f) t z - ε) ≤ Δ w 0 := by
    obtain ⟨δ,hδ,hsmall⟩ := uniform_ellipsoids hg hz A hε
    apply laplacian_of_sphere_lower hw (lt_min hρ hδ)
    intro r hr hr'
    rw [hw0,← hs r hr (hr'.trans (min_le_left _ _))]
    apply green_sphere_comparison hu hg A ht
    intro p hp
    have hc : Continuous (fun y => u (p + A y)) := by fun_prop
    have h0 : u p = (fun y => u (p + A y)) 0 := by simp
    rw [h0]
    apply sphere_lower_of_upper_tests hc hr
    intro x hx ψ hψ hcontact hle
    obtain ⟨hmem,hval⟩ := hsmall p hp x
      (closedBall_subset_closedBall (hr'.trans (min_le_right _ _)) (ball_subset_closedBall hx))
    exact (mul_lt_mul_of_pos_left hval (by positivity : (0:ℝ) < 4 * n)).trans_le
      (h.viscosity_laplacian hn hu hf hM hdet A hA hmem hψ hcontact hle)
  by_contra! hlt
  let ε := ((n:ℝ) * green (root f) t z - (M * averageHessian u t z).trace.re) / (2 * n)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have heq : ε * (2 * n) = (n:ℝ) * green (root f) t z -
      (M * averageHessian u t z).trace.re := div_mul_cancel₀ _ (by positivity)
  linarith only [htrace,hlt,heq,hav ε hε]

end PDEWeak
