import RigidityCompactness
import PoincareLib.Geometry.Riemannian.Compactness.IntrinsicMetric
import PoincareLib.Geometry.Riemannian.Connection.Construction

/-! Inspect hypotheses and result types, including earlier conditional interfaces. -/
open PoincareMT KahlerRigidity KahlerRigidity.Liu
open KahlerRigidity.Liu.ParallelComplexStructure
set_option pp.universes false

#check @paper_main_results
#check @theorem_1_6_paper
#check @theorem_1_7_all_dimensions
#check @theorem_1_8_paper
#check @theorem_1_9
#check @theorem_6_2_rank
#check @KahlerRigidity.ExampleMetric.ProductGeometry.proposition_5_1
#check @RiemannianMetric.toMetricSpace
#check @RiemannianMetric.leviCivitaData
#check @ParallelComplexStructure
#check @MetricComplete
#check @KahlerFactor.theorem_2_5_covariant
#check @KahlerFactor.Decomposition.theorem_3_1
#check @KahlerLift.theorem_3_3_by_translation
#check @KahlerRigidity.KahlerFactor.splittingThrough
#check @KahlerRigidity.KahlerFactor.Decomposition.theorem_3_1_of_splitting
#check @KahlerRigidity.KahlerFactor.flat_of_splitting
#check @KahlerRigidity.first_dimension_dichotomy

#check @KahlerRigidity.Liu.ParallelComplexStructure.dimension_gap_of_splitting
#check @KahlerRigidity.volume_growth_of_limit_alternative
#check @KahlerRigidity.second_rigidity_of_limit_alternative
#check @KahlerRigidity.Liu.ParallelComplexStructure.second_rigidity_of_uniformization
#check @KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_uniformization
#check @KahlerRigidity.Liu.ParallelComplexStructure.theorem_1_9_of_simply_connected_lift
#check @_root_.CheegerColding.ricci_measured_compactness
#check @KahlerRigidity.Liu.ParallelComplexStructure.uniformization_of_maximal_volume_growth
#check @KahlerRigidity.Liu.ParallelComplexStructure.lemma_4_1_and_4_3
#check @KahlerRigidity.Liu.ParallelComplexStructure.section_four_geometry
#check @KahlerRigidity.sharp_thresholds
#check @KahlerRigidity.largest_and_second_largest
#print PoincareMT.LeviCivitaData
#print ParallelComplexStructure
#print AtlasCompatible
#print NonnegativeBisectional
#print KahlerRigidity.N₁
#print KahlerRigidity.N₂
#print KahlerRigidity.N₃
#print KahlerRigidity.HasGrowth
#print KahlerRigidity.O
#print KahlerRigidity.holAlgebra
#print KahlerRigidity.FlatAt
#print KahlerRigidity.MaximalVolumeGrowth
#print KahlerRigidity.BiholomorphicToSpace
#print KahlerRigidity.KahlerFactor
#print KahlerRigidity.KahlerFactor.Split
#print KahlerRigidity.KahlerFactor.Decomposition
#print KahlerRigidity.KahlerFactor.Extremal
#print _root_.CheegerColding.RicciModel

open KahlerRigidity.PaperSupplement

#print HermitianData
#print HermitianData.Compatible
#print HermitianData.Closed
#check @from_closed_main
#check @from_closed_large_order
#check @from_closed_sectional
#check @covariantVanishing_iff_le_orderAt
#check @theorem_2_4_order
#check @lemma_2_9_all
#check @remark_2_10_all
#check @remark_2_11_ii_all
#check @Alternating.subsequence_matters
#check @Alternating.aligned_samples
#check @Alternating.square_needs_degree_two
