import KahlerRigidity.PaperAuxiliaryOrder
import KahlerRigidity.PaperAuxiliaryBounds
import KahlerRigidity.PaperAuxiliaryTranslation

/-!
# Auxiliary statements of Sections 2 and 3

The order and lifting results in the geometric setting are
`Liu.ParallelComplexStructure.theorem_2_4` and `KahlerLift.lemma_2_6`.
The Euclidean results are `theorem_2_7` and `theorem_2_8`.
The two flat quotient statements are `KahlerLift.theorem_3_3` and
`lemma_3_4`. The three steps of the translation argument, including the
coefficient comparison, are combined in `PaperDeck.isometry_fixed_point`.
The mixed polynomial dimension and the two subsequent
remarks are in `PaperMixed`.

For q = 0 the real Laplacian is identically zero. In this case its
kernel contains every polynomial, so there is no dimension loss.
-/

namespace KahlerRigidity.PaperMixed

/-- The dimension for all triples of nonnegative integers. -/
theorem mixed_dimension (p q d : ℕ) :
    Module.finrank ℂ (mixedSpace p q d) =
      if q = 0 then (p+d).choose d
      else (p+q+d).choose (p+q) - (p+q+d-2).choose (p+q) := by
  split
  next h => subst q; exact full_space (Or.inl rfl)
  next h => exact lemma_2_9 p (Nat.pos_of_ne_zero h) d

end KahlerRigidity.PaperMixed
