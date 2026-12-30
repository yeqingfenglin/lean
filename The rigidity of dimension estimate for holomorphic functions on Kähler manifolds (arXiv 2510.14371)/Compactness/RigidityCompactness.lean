import Applications.AlternatingCheck
import Applications.AttainedDimensions
import Applications.BoundaryCheck
import Applications.ClosedFormCheck
import Applications.CurvatureCheck
import Applications.GrowthRank
import Applications.IntrinsicCheck
import Applications.IntroductoryStatements
import Applications.KahlerLimitSpace
import Applications.LiuCriterion
import Applications.MixedLimitBridge
import Applications.OrderCheck
import Applications.ProjectiveLine
import Applications.RigidityTheorems
import Applications.SecondRigidity
import Applications.SectionalNullity
import Applications.SectionalQuestions
import Applications.SectionFour
import Applications.SectionFourDimension
import Applications.SectionFourFunctions
import Applications.SectionFourIdentification
import Applications.SectionFourLimits
import Applications.SectionFourPaper
import Applications.SectionTwoCorrections
import Applications.SharpThresholds
import Applications.StandardCheck
import KahlerRigidity

/-!
# The rigidity paper and its measured compactness proofs

This entry point imports both libraries. The theorem
`KahlerRigidity.Liu.ParallelComplexStructure.rigidity_theorems`
states the sharp bounds and rigidity implications together.
Use `paper_main_results` in the same namespace for the complete
Section 1 statement, including real orders and cardinal ranks.
The namespace `KahlerRigidity.PaperSupplement` provides the formulation
from a closed fundamental form and tests of the boundary cases.
-/
