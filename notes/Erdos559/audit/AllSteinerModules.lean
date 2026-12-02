import notes.Erdos559.SteinerMatchingLayerAlternatives
import notes.Erdos559.SteinerRichMatchingLayer
import notes.Erdos559.SteinerDensifierAlignment
import notes.Erdos559.SteinerRegularSupports
import notes.Erdos559.SteinerSampledCliqueMono
import notes.Erdos559.SteinerMonochromaticTree
import notes.Erdos559.SteinerBlueTree
import notes.Erdos559.SteinerRedCubeLift
import notes.Erdos559.SteinerMultipartiteCube
import notes.Erdos559.SteinerObservedActivations
import notes.Erdos559.SteinerLayerRegularityTransfer
import notes.Erdos559.SteinerDensifierRed
import notes.Erdos559.SteinerDensifierLower
import notes.Erdos559.SteinerDensifierIncidence
import notes.Erdos559.SteinerLayerOverlap
import notes.Erdos559.SteinerLayerUniformity
import notes.Erdos559.SteinerLayerCoupling
import notes.Erdos559.SteinerUnionRate
import notes.Erdos559.SteinerRegularityTransfer
import notes.Erdos559.SteinerMatchingVerified
import notes.Erdos559.SteinerRobustSampling
import notes.Erdos559.SteinerDenseRegularCollection
import notes.Erdos559.SteinerRandomHostBudget
import notes.Erdos559.SteinerBaseSelection
import notes.Erdos559.SteinerMatchingExtraction
import notes.Erdos559.SteinerConditionalLaw

/-! Combined axiom audit of the checked sparse-host notes, including the accepted Erdős 19 theorem. -/
#print axioms SteinerUpperUniform.two_sided_failure_mass_le
#print axioms SteinerUpperUniform.failure_tends_to_zero
#print axioms SteinerLemma54.lemma54
#print axioms PaperBlockThinning.graph_law
#print axioms BlockThinning.cond_marginal
#print axioms SteinerEquipartition.lemma58
#print axioms RegularCollection.claim_one
#print axioms SteinerDenseRegular.extract
#print axioms SteinerBaseSelection.choose_base
#print axioms SteinerConditionalLaw.conditional_probability
#print axioms SteinerMatchingVerified.lemma513
#print axioms SteinerRandomHostBudget.conditional_failure_tendsto
#print axioms SteinerRegularityTransfer.finite_family
#print axioms SteinerRegularityTransfer.lemma510
#print axioms SteinerLayerCoupling.coupling
#print axioms SteinerLayerCoupling.graphs_nested
#print axioms SteinerLayerCoupling.edge_marginal
#print axioms SteinerLayerCoupling.marginal_limit
#print axioms SteinerUnionRate.ratio_limit
#print axioms SteinerLayerUniformity.failure_mass_le
#print axioms SteinerLayerUniformity.lemma519
#print axioms SteinerLayerOverlap.finite_failure
#print axioms SteinerLayerOverlap.lemma520
#print axioms SteinerDensifierIncidence.claim4
#print axioms SteinerDensifierIncidence.claim5
#print axioms SteinerDensifierLower.large_cuts_whp
#print axioms SteinerBicliqueDensity.graph_red_half
#print axioms SteinerDensifierNiceLayer.nice_layer_cut
#print axioms SteinerDensifierRedUnion.red_density
#print axioms SteinerDensifierAdaptiveSizes.adaptive_whp
#print axioms SteinerDensifierRed.after_alignment_whp
#print axioms SteinerObservedActivations.joint_event
#print axioms SteinerConditionalPieces.marked_edges_tail
#print axioms SteinerProjectionOverlap.marked_bounds
#print axioms SteinerProjectedCutTail.fixed_cut
#print axioms SteinerConditionalUniform.finite_claim7
#print axioms SteinerConditionalClaimSeven.claim7
#print axioms SteinerLayerRegularityTransfer.lemma523
#print axioms SteinerCommonMatches.simultaneous
#print axioms SteinerMultipartiteCube.contains
#print axioms SteinerBicliqueDensity.few_missing_pairs
#print axioms SteinerDenseTransfer.contains
#print axioms SteinerRedCubeLift.contains
#print axioms SteinerBlueSlots.allocate
#print axioms SteinerBlueTreeLift.degree_occupancy
#print axioms SteinerTreeRoot.ofTree
#print axioms SteinerBlueTree.contains
#print axioms SteinerTruncationTree.isTree
#print axioms SteinerTruncationTree.degree_le
#print axioms SteinerBlueOrMultipartite.dichotomy
#print axioms SteinerMonochromaticTree.contains
#print axioms SteinerMonochromaticTree.uniform
#print axioms SteinerRamseyFibres.majority
#print axioms SteinerLayerMonochromatic.of_joint
#print axioms SteinerMatchingLayerMono.monochromatic_at_scale
#print axioms SteinerLayerMonoScale.parameters
#print axioms SteinerSampledCliqueMono.whp
#print axioms SteinerBluePacking.pack_or_delete
#print axioms SteinerDensifierAlternative.in_layer
#print axioms SteinerDensifierAlternative.trim_uniform
#print axioms SteinerDensifierInterface.niceLayer
#print axioms SteinerAlignmentRates.claim6
#print axioms SteinerRegularSupports.good_nonempty
#print axioms SteinerDensifierAlignment.aligned_cells
#print axioms SteinerRichMatchingLayer.rich_count
#print axioms SteinerRichMatchingLayer.packingSize_bounds
#print axioms SteinerRichMatchingLayer.alternative
#print axioms SteinerRichMatchingLayer.trim_of_mass
#print axioms SteinerRichMatchingLayer.matching_majority
#print axioms SteinerMatchingLayerAlternatives.uniform
#print axioms SteinerMatchingLayerAlternatives.deletion_cores
