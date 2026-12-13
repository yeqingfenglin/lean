import PDEWeak.DoSmoothing
import PDEWeak.DoRealSlice
import PDEWeak.DoSliceCompact
import PDEWeak.DoSliceSmooth

/-!
# A single spatial estimate suffices for the weak mean field equation

The explicit weak profile identifies the uniform limit without passing
the flow equation to that limit. At time 1/4 the rescaled slice is the
original solution. Compactness in C² and the elliptic bootstrap on the
ball then give smoothness. No estimates for third or mixed derivatives
of the parabolic problem are used here.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Metric Set
open scoped ComplexOrder ContDiff NNReal Topology
open KEBall KEBall.BedfordTaylor KEBall.MoserTrudinger CriticalMT
open PshLines.FirstPass (ComplexModel)
noncomputable section
namespace PDEWeak

variable {n : ℕ} {Λ : ℝ}

/-- Remaining estimate for smooth approximants in the mean field
application. Only the real spatial Hessian at t = 1/4 occurs here.
The exponent and bound must be uniform over the controlled family. -/
def DoSliceEstimate (n : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ M m A : ℝ, 0 < M → 0 < m → 0 < A →
    ∀ G : ℝ≥0, ∃ α H : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ U : ℝ → ComplexModel n → ℝ, ControlledFlow b (1/8) M m A G U →
        (∀ x ∈ closedUnitBall n, ‖sliceHessian (doRealSlice U) x‖ ≤ H) ∧
        HolderOnWith H α (sliceHessian (doRealSlice U)) (closedUnitBall n)

/-- The regularity argument for Proposition 3.3 using only one spatial
slice. The smooth solver and the slice estimate are explicit inputs. -/
theorem BoundedSolution.closed_smooth_of_slice {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) :
    ∃ w : E n → ℝ, ContDiffOn ℝ ∞ w (closedUnitBall n) ∧ EqOn w 0 (unitSphere n) ∧
      ∀ x ∈ unitBall n, w x = u (complexCoordinates n x) := by
  obtain ⟨_,v,_,hv,hp,he,hz,_⟩ := h.exists_global_extension hn
  have hb := h.coefficient_pos hn
  obtain ⟨U,V,happ⟩ := do_approximation hn solve hv hp hz hb
  obtain ⟨M,m,A,G,hM,hm,hA,hctrl⟩ := happ.controlled hn hb (s := 1/8) (by norm_num)
  obtain ⟨α,H,hα,hα',hess⟩ := est _ hb M m A hM hm hA G
  obtain ⟨N,hN⟩ := eventually_atTop.1 hctrl
  have hc := fun j : ℕ => hN (j+N) (Nat.le_add_left N j)
  have hs := fun j : ℕ => do_real_slice_bounds (hc j).flow
    ((hc j).first (1/4) (by norm_num)).1
  have hH := fun j : ℕ => hess _ (hc j)
  have hV := h.approximation_eq hn hv he hz happ (1/4) (by norm_num)
  have hlim := (happ.real_slice hV).seq_tendstoUniformlyOn (fun j => j+N)
    (tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id)
  obtain ⟨hw,hh⟩ := do_slice_compact (G := 2*G) hα (fun j => (hs j).1)
    (fun j x hx => by simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using (hs j).2 x hx)
    (fun j => (hH j).1) (fun j => (hH j).2) hlim
  let w := v ∘ complexCoordinates n
  have hw0 : EqOn w 0 (unitSphere n) := by
    intro x hx
    exact hz (mem_sphere_zero_iff_norm.mpr
      (((complexCoordinates n).norm_map x).trans (mem_sphere_zero_iff_norm.mp hx)))
  have hwe (x : E n) (hx : x ∈ unitBall n) : w x = u (complexCoordinates n x) :=
    he (mem_ball_zero_iff.mpr (((complexCoordinates n).norm_map x).trans_lt
      (mem_ball_zero_iff.mp hx)))
  exact ⟨w,h.smooth_of_holder_slice hn hw hw0 hwe hα hα' hh,hw0,hwe⟩

/-- Recover the precise normalized smooth equation from the representative. -/
theorem BoundedSolution.meanField_of_closed {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n)
    (hs : ∃ w : E n → ℝ, ContDiffOn ℝ ∞ w (closedUnitBall n) ∧ EqOn w 0 (unitSphere n) ∧
      ∀ x ∈ unitBall n, w x = u (complexCoordinates n x)) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧
      ∀ x ∈ unitBall n, v x = u (complexCoordinates n x) := by
  obtain ⟨w,hw,hw0,hwe⟩ := hs
  obtain ⟨v,hv,he⟩ := exists_smoothNear_closedUnitBall_of_contDiffOn hw
  have hve (x : E n) (hx : x ∈ unitBall n) : v x = u (complexCoordinates n x) :=
    (he (ball_subset_closedBall hx)).trans (hwe x hx)
  have hc : ContDiffOn ℝ 2 v (unitBall n) := fun _ hx =>
    ((hv.contDiffAt (ball_subset_closedBall hx)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffWithinAt
  have hd := h.classical_of_C2_slice hn hc hve
  have hz := partition_of_representative (u := u) hn hv hve
  have hcoeff : Λ / (2 * Real.pi)^n / MeanField.Z v = coefficient Λ u := by
    have hpos := Weak.Z_pos hn (h.toWeak hn).mem
    rw [hz,coefficient,mul_pow]
    field_simp
  refine ⟨v,⟨h.positive,?_⟩,hve⟩
  rw [hcoeff]
  refine ⟨h.coefficient_pos hn,hv,fun x hx => (hd x hx).1,?_,?_⟩
  · intro x hx
    rw [posDef_det_eq_ofReal_re (hd x hx).1,(hd x hx).2,Complex.ofReal_mul]
  · exact fun _ hx => (he (sphere_subset_closedBall hx)).trans (hw0 hx)

theorem BoundedSolution.meanField_of_slice {u : ComplexModel n → ℝ}
    (h : BoundedSolution Λ u) (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧
      ∀ x ∈ unitBall n, v x = u (complexCoordinates n x) :=
  h.meanField_of_closed hn (h.closed_smooth_of_slice hn solve est)

variable {u : ComplexModel n → EReal}

/-- The weak representative and uniform positivity on the closed ball,
with the two analytic inputs visible in the statement. -/
theorem weak_regular_of_slice (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) (h : Weak.Solution Λ u) :
    ∃ v : E n → ℝ, MeanField.Solution Λ v ∧ EqOn u (realModelPotential v) (complexUnitBall n) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ x ∈ closedUnitBall n, ∀ z : E n,
        l * ‖z‖^2 ≤ realMetricForm v x z z := by
  obtain ⟨v,hv,he⟩ := (real_representative hn h).meanField_of_slice hn solve est
  refine ⟨v,hv,?_,uniform_metric_bound hn hv⟩
  intro x hx
  have hx' : (complexCoordinates n).symm x ∈ unitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  unfold realModelPotential
  rw [he _ hx',LinearIsometryEquiv.apply_symm_apply]
  exact ((Weak.real_valued hn h.mem (h.coeff_pos hn) h.equation).1 x hx).symm

theorem weak_existence_iff_of_slice (hn : 0 < n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) :
    (∃ u : ComplexModel n → EReal, Weak.Solution Λ u) ↔
      0 < Λ ∧ Λ < MeanField.criticalMass n := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨v,hv,_⟩ := weak_regular_of_slice hn solve est h
    exact (MeanField.existence_iff_of_pos hn).mp ⟨v,hv⟩
  · rintro ⟨hΛ,hl⟩
    exact ⟨_, Weak.explicit_solution hn hΛ hl⟩

theorem weak_classification_of_slice (hn : 2 ≤ n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) (h : Weak.Solution Λ u) :
    0 < Λ ∧ Λ < MeanField.criticalMass n ∧
    EqOn u (realModelPotential (radialPotential n (MeanField.parameter n Λ)))
      (complexUnitBall n) := by
  obtain ⟨v,hv,he,_⟩ := weak_regular_of_slice (by omega) solve est h
  obtain ⟨hΛ,hl,hr⟩ := MeanField.classification hn hv
  refine ⟨hΛ,hl,he.trans ?_⟩
  intro x hx
  have hx' : (complexCoordinates n).symm x ∈ unitBall n :=
    mem_ball_zero_iff.mpr (((complexCoordinates n).symm.norm_map x).trans_lt (mem_ball_zero_iff.mp hx))
  exact congrArg (fun a : ℝ => (a : EReal)) (hr (ball_subset_closedBall hx'))

theorem weak_uniqueness_of_slice (hn : 2 ≤ n) (solve : SmoothCompatibleExistence n)
    (est : DoSliceEstimate n) {v : ComplexModel n → EReal}
    (hu : Weak.Solution Λ u) (hv : Weak.Solution Λ v) : EqOn u v (complexUnitBall n) :=
  (weak_classification_of_slice hn solve est hu).2.2.trans
    (weak_classification_of_slice hn solve est hv).2.2.symm

end PDEWeak
