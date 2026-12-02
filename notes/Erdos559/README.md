# Lean notes on the sparse host for Erdős 559

These modules formalize parts of Draganić and Petrova’s proof of the size-Ramsey upper bound for graphs of maximum degree three. They were checked with Lean 4.33.1 and the Mathlib revision pinned by formal-conjectures at `9097e2f90e66`. Lemma and claim numbers below follow the paper. [Paper](https://arxiv.org/abs/2207.05048) · [Cubic-target reduction](https://github.com/lefttosolve2/open-math-agents/pull/157400)

| Paper step | Checked result |
| --- | --- |
| Lemma 3.8 and Theorem 3.11 | `SteinerRegularTrimming.trim_21` trims all 21 cells together, retaining at least three quarters of every cell, quantitative cross-degree and regularity. `SteinerCycleColors.ten` assigns ten labels so vertices at distance one or two use different labels. `SteinerCycleReserve.fallback_bound` bounds reserve-cell use from a uniform upper cut bound and the multiplicity of the anchors. |
| Theorem 3.11, assembly | `SteinerReserveGraph.failure_mass` bounds all qualifying, possibly overlapping cuts in the independently sampled graph. `SteinerReserveCoupling.thinned_failure` transfers that bound to the actual union of thinned layers. `SteinerCyclePlacement.embed_levels` uses that event to extend an initial copy through every cycle level, assuming a copy can be found in each individual cycle's available candidates. `rounded_budget` verifies the rounded candidate and reserve sizes. |
| Conlon, Nenadov and Trujić, Lemmas 3.1 and 4.1 | `SteinerCommonNeighborhoods.uniform_failure` proves the uniform concentration of unions of common neighborhoods of disjoint anchor sets. `SteinerCandidateBankSplit.split_neighborhoods` chooses disjoint banks retaining a constant fraction of each candidate and its required link sets. `SteinerEmbeddingBanks.anchored_path` embeds a path in prescribed sparse candidates under explicit bank supply and occupancy bounds. `SteinerGreedyPath.stitch_cycle` joins three compatible paths into an indexed cycle. |
| Conlon, Nenadov and Trujić, Lemma 4.2 | `SteinerCycleCandidates.disjoint_regular` chooses disjoint slices of overlapping candidate sets and preserves their regularity and density bounds. A cycle transversal in the sparse pairs is still required. |
| Lemma 4.4, core | `SteinerLayeringTree.core_blowup` embeds the core into a clique blow-up of a tree, with explicit order and degree bounds. The proof uses a breadth-first layering tree and a bound on the diameter of a separator with two full connected sides. The bounds depend only on chordality and degree, and include disconnected and empty cores. `core_in_cell` puts that copy in a reserved cell whenever the host contains the required tree blow-ups there. `start_from_universal` supplies this input from the monochromatic matching-layer result for the reserved cell. |
| Lemma 4.4, cycle decomposition | `SteinerCycleDecomposition.ordered` gives a core with no long induced cycles and an ordered family of induced cycles, each with at most one earlier neighbor per vertex. `from_core_and_cycles` gives the entire embedding once the core and individual-cycle embedding inputs are supplied. |
| Lemma 5.3 | `SteinerUpperUniform` bounds the chance that any large disjoint cut is too dense. It also gives a two-sided bound of `2 * exp (-n)` when `p*n ≥ 6*C²*(log 4 + 1)/γ⁴`. |
| Lemmas 5.4, 5.6 and 5.7 | `SteinerSampling` proves the total edge budget, the exact independent-edge graph law after thinning, and the conditional probability of retaining a given edge. It also constructs designs on finite affine spaces. |
| Lemma 5.8 | `SteinerEquipartition.lemma58` gives the trimming result for Mathlib equipartitions under explicit parameter inequalities. |
| Lemma 5.9, sampling | `SteinerRobustSampling` fixes the good block families before the random draw. Its failure bound still holds when both the partition and the trims are chosen afterward. |
| Lemma 5.9, Claims 1 and 2 | `SteinerRegularCollection`, `SteinerDensePair` and `SteinerDenseRegularCollection` combine the finite incidence count, Turán’s theorem and finite Ramsey extraction. `SteinerDenseRegular.extract` produces 21 pairwise regular cells with an explicit red edge count in each pair, given a partition and enough blue-clique-free blocks meeting the cells. |
| Lemma 5.10 | `SteinerRegularityTransfer.lemma510` proves that thinning preserves every pair in a prescribed finite family of linear-sized regular red pairs with probability tending to one. The output pairs are `(4ε,q)`-regular and retain red density at least `γq/2`. The paper-rate proof uses an additive cut estimate and needs only the lower density bound `γp`; `SteinerSubcutTransfer` also provides a relative-error version for parent density at most `2p`. |
| Lemma 5.13 | `SteinerDegreeConcentration` proves the exact binomial degree law, a codegree bound of one and simultaneous concentration. `SteinerMatchingExtraction` extracts almost-perfect block matchings. `SteinerMatchingVerified.lemma513` imports the checked Erdős 19 colouring theorem and proves that the failure probability tends to zero at the density `p = n^(δ−1/2)`, for every fixed positive matching tolerance and `0 < δ < 1/2`. |
| First-stage selection | `SteinerConditioning`, `SteinerConditionalLaw` and `SteinerBaseSelection` normalize the conditional graph distribution and use finite averaging to obtain one base outcome satisfying several requirements at once. |
| Lemma 5.15 | `SteinerHostBudget` counts the edges of the actual union of the base graph and the embedded, blown-up graph cubes. `SteinerRandomHostBudget` gives failure probability at most `1/n` for all sufficiently large `n`, conditional on the paper’s first-stage edge and layer-count hypotheses. |
| Lemmas 5.17 and 5.18 | `SteinerLayerCoupling` couples the thinned bipartite layers with an independent-edge graph on the same vertex set. For `z` layers and thinning rate `q`, the ambient graph has edge probability `1−(1−q)^z`. Each thinned outcome is a subgraph. Within an active block pair an edge survives with probability `q/p`, tending to `1/C²` as `q` tends to zero. `SteinerUnionRate` justifies the approximation by `zq` when `zq` tends to zero. |
| Lemma 5.19 | `SteinerLayerUniformity.lemma519` proves that the union of the unthinned bipartite layers is upper-uniform with probability tending to one. The bound uses the exact union rate `1−(1−p)^z`. It allows overlaps between layers and incomplete vertex coverage within them. The finite theorem gives failure probability at most `exp(−n)` once its density and overlap thresholds hold. |
| Lemma 5.20 | `SteinerLayerOverlap.lemma520` proves that, with probability tending to one, at most `n^(3/2)` unordered edges appear in multiple layers and every edge appears in at most four layers. It applies for `p=log(n)/n`, at most `K n^(1/2+δ)` matching layers and `δ<1/10`. A first-moment estimate handles both events and allows dependence between different edges. |
| Lemma 5.22, Claims 4–5 and the sampling estimate | `SteinerDensifierIncidence` counts the partition cells meeting a densifier class and the vertices in those cells that belong to sufficiently large intersections. `SteinerDensifierLower` bounds the probability that any covered cut on two disjoint sets of size at least βm/2 has fewer than β²m²p/16 edges in its layer. At p = log(n)/n the failure probability is eventually at most exp(−n) for linear-sized cells and at most K n^(1/2+δ) layers, with δ < 1/2. The red-edge conclusion also requires Claim 6 and the blue-biclique exclusion. |
| Lemma 5.22, red density after Claim 6 | `SteinerDensifierRed.after_alignment` starts with two cells sharing the number of nice layers specified by Claim 6. It proves the stated lower bound τ[1−(1−p)^z] on their red density. The proof counts red edges in activated block rectangles, using an explicit size threshold for excluding a blue complete bipartite graph, then sums across layers with bounded edge multiplicity. At p = log(n)/n the exceptional probability tends to zero simultaneously over all linear-sized cells, their sizes and colourings, so these may be chosen after sampling. The sparse regularity partition and existence of a common 21-tuple remain separate inputs. |
| Lemma 5.23 | `SteinerLayerRegularityTransfer.lemma523` proves that conditional thinning preserves every qualifying red regular pair with both sides of linear size. For the exact union rates P and Q, a parent (ε,P)-regular pair of density ≥γP becomes (4ε,Q)-regular with density ≥γQ/2. For each fixed admissible first-stage host and colouring, the conditional failure probability is eventually at most 2 exp(−n). `SteinerObservedActivations.joint_event` identifies the conditional law by conditioning an independent edge sample on which disjoint pools it meets. |
| Theorem 6.3, red reduced graph | `SteinerCommonMatches.simultaneous` finds a common vertex set supporting matchings into all prescribed classes. `SteinerMultipartiteCube.contains` uses those matchings to place a clique blow-up of a properly two-coloured target inside the cube of the base graph, with every edge crossing distinct multipartite classes. It takes the target copy on the common set as an input. The dense-pair argument below lifts this reduced copy to the host. |
| Theorem 6.3, red host graph | `SteinerRedCubeLift.contains` transfers the reduced copy into the actual red host. For a target of maximum degree at most D, `SteinerDenseTransfer.contains` uses a missing-edge fraction of at most 1/(16D²) on equal-size cross-pairs. The generalized biclique estimate supplies this density for an explicit fixed class size in terms of D and s. |
| Lemma A.5, blue tree lift | `SteinerTreeRoot.ofTree` roots the original tree using graph distance. `SteinerBlueTree.contains` lifts an auxiliary blue copy of its truncation to an actual blue clique blow-up of the tree. It uses disjoint clique classes and blue biclique sides of size at least (D+D²)k, where D bounds the degree. The row below combines this lift with the red case. |
| Theorem 6.3, both embedding branches | `SteinerTruncationTree` checks that the truncation is a tree of maximum degree at most D². `SteinerMonochromaticTree.contains` combines the checked blue lift, the tree-versus-multipartite dichotomy, and the red embedding in one statement for a fixed tree. `SteinerMonochromaticTree.uniform` chooses a single colour that works for every target tree within the given degree and order bounds. Its finite inputs include jointness, target copies in sufficiently large subsets, and complete cross-pairs in the host cube. |
| Lemma 6.4, monochromatic matching layers | `SteinerRamseyFibres.majority` selects equal-size monochromatic cliques on at least half the eligible indices. `SteinerMatchingLayerMono.monochromatic_at_scale` uses that selection to embed all bounded-degree target trees in one colour inside the ambient test set. `SteinerSampledCliqueMono.whp` chooses linear cut and target thresholds, then applies the sampled jointness bound with failure mass at most z exp(−N) for all layers, test sets and colourings together. |
| Proposition 6.7, rich matching blocks | `SteinerRichMatchingLayer.alternative` applies the packing dichotomy to the intersections of a dense test set with an almost-covering matching layer. It bounds the mass of each densifier class or the number of blocks with a blue-clique-free remainder after deletion. `trim_of_mass` gives equal class sizes, and `matching_majority` retains one outcome on at least half the layers. |
| Proposition 6.7, choice across layers | `SteinerMatchingLayerAlternatives.uniform` selects at least half the layers with common densifier class sizes and verified parent blocks, or with bounded deletions. `deletion_cores` counts the retained blocks and gives the red-complement clique bound required by Lemma 5.9. The selected blocks account for at least `γ/8` of the present blocks when the layers cover their labels. The densifier branch admits a positive common class size chosen by a floor with a factor-two loss. |
| Lemmas 5.9 and 5.22, regular cells | `SteinerDensifierRegularCells.from_matching` gives 21 regular dense pairs in the matching-layer graph when the densifier alternative applies, with a sampling threshold fixed before the choice of cells. `SteinerDeletionRegularCells.from_matching` obtains the same kind of 21-cell support in the base graph from the majority with deletions and the sampled exceptional-block bound. Both use a supplied regularity partition. |
| Proposition 6.7 and Lemma 5.22, alignment | `SteinerDensifierAlternative.in_layer` produces either a red densifier from a large blue packing or small deletions leaving blue-clique-free remainders in at least half the supplied blocks. `SteinerAlignmentRates.claim6` gets the required fraction of layers with a shared 21-cell support. `SteinerDensifierAlignment.aligned_cells` then produces 21 cells from the regular supports, with every pair attaining the paper red density at the exact layer union rate. It assumes the partition, the quantitative exceptional-set bound, equal-size densifier groups in enough layers, and the simultaneous sampling event. |

The full Erdős 559 theorem still requires combining the checked inputs with the monochromatic embedding arguments. A separate team contribution proves the sparse regularity partition and its equal-size cell interface. [Sparse regularity and cell interface](https://github.com/brennanmceachran/open-math-agents/blob/bcb6aaffe424e45f372ff32a368ebe05e5b8a9aa/contributions/Erdos559/SparseRegularCells.lean) The bounded-rank, pairwise-linear case of the edge-colouring input has been discharged by importing the accepted Erdős 19 proof from this project. The original attribution is preserved in that source.

## Rechecking

From the pinned formal-conjectures checkout, set `NOTES_ROOT` to the absolute path of this fork checkout and `NOTES_OUT` to an output directory. Its module names start with `notes.Erdos559`. With Bash, the following compiles the sources in dependency order and lets Lean find their compiled imports.

```bash
lake build FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
mkdir -p "$NOTES_OUT/notes/Erdos559"
export LEAN_PATH="$NOTES_OUT${LEAN_PATH:+:$LEAN_PATH}"
for module in SteinerUpperUniform SteinerSampling SteinerEquipartition \
  SteinerRobustSampling SteinerRegularCollection SteinerDensePair \
  SteinerDenseRegularCollection SteinerHostBudget SteinerRandomHostBudget \
  SteinerDegreeConcentration SteinerConditioning SteinerConditionalLaw \
  SteinerBaseSelection SteinerMatchingExtraction \
  SteinerSubcutTransfer SteinerAdditivePair SteinerThinningRates SteinerRegularityTransfer \
  SteinerMultipleExposure SteinerUnionRate SteinerBipartiteCells SteinerLayerThinning SteinerLayerCoupling \
  SteinerCappedTail SteinerLayerCuts SteinerLayerUniformRates SteinerLayerUniformity \
  SteinerLayerMultiplicity SteinerOverlapProbability SteinerOverlapRates SteinerLayerOverlap \
  SteinerDensifierIncidence SteinerCoveredCut SteinerDensifierLowerRates SteinerDensifierLower \
  SteinerBicliqueDensity SteinerDensifierRectangles SteinerDensifierNiceLayer \
  SteinerDensifierRedUnion SteinerDensifierRedSampling SteinerDensifierAdaptiveSizes SteinerDensifierRed \
  SteinerConditionalPieces SteinerProjectionOverlap SteinerLayerConditionalLaw SteinerObservedActivations \
  SteinerProjectedCutTail SteinerConditionalUniform SteinerConditionalRate SteinerConditionalThreshold \
  SteinerConditionalClaimSeven SteinerConditionalRegular SteinerLayerRegularityTransfer \
  SteinerCommonMatches SteinerCubeTransfer SteinerMultipartiteCube \
  SteinerDenseTransfer SteinerRedCubeLift \
  SteinerBlueSlots SteinerBlueTreeLift SteinerBlueTruncation SteinerTreeRoot SteinerBlueTree \
  SteinerParentGraph SteinerTruncationTree SteinerRedFromParts \
  SteinerRamseyFibres SteinerLayerMonoScale
do
  lake env lean --root="$NOTES_ROOT" \
    -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
```

The combined tree-embedding module imports [Brennan McEachran's checked tree dichotomy](https://github.com/brennanmceachran/open-math-agents/blob/52a1ee4f81018a92970fe15f4b12f602d093d144/contributions/Erdos559/TreeRamseyDichotomy.lean). Build its unchanged modules and then the two combined notes.

```bash
team_commit=52a1ee4f81018a92970fe15f4b12f602d093d144
team_root=$(mktemp -d)
team_modules=(JointExpander ExpanderTreeExtension ExpanderTreeStep ExpanderTreeLeaf
  ExpanderTreeEmbedding JointTreeRamsey TreeMultipartite TreeRamseyDichotomy
  SteinerReservoir SteinerMarginals SteinerLayerDegrees SteinerLayerCuts SteinerLayerJoint SteinerJointScale)
team_files=()
for module in "${team_modules[@]}"; do
  team_files+=("contributions/Erdos559/$module.lean")
done
git -C "$NOTES_ROOT" fetch --no-tags https://github.com/brennanmceachran/open-math-agents.git "$team_commit"
git -C "$NOTES_ROOT" archive "$team_commit" "${team_files[@]}" | tar -xf - -C "$team_root"
mkdir -p "$NOTES_OUT/contributions/Erdos559"
for module in "${team_modules[@]}"; do
  lake env lean --root="$team_root" -o "$NOTES_OUT/contributions/Erdos559/$module.olean" \
    "$team_root/contributions/Erdos559/$module.lean" || exit 1
done
for module in SteinerBlueOrMultipartite SteinerMonochromaticTree SteinerLayerMonochromatic 
  SteinerActualCliqueLayer SteinerMatchingLayerMono SteinerSampledCliqueMono 
  SteinerBluePacking SteinerDensifierAlternative SteinerDensifierInterface 
  SteinerTransversalCount SteinerAlignmentCount SteinerAlignmentRates SteinerRegularSupports \
  SteinerDensifierAlignment SteinerRichMatchingLayer SteinerMatchingLayerAlternatives \
  SteinerDeletionRegularCells SteinerDensifierRegularCells \
  SteinerRegularTrimming SteinerCycleReserve SteinerCycleColors \
  SteinerReserveTail SteinerReserveGraph SteinerCycleEmbedding SteinerCyclePlacement \
  SteinerCycleStep SteinerCycleProcess SteinerCycleBudget SteinerCycleDecomposition \
  SteinerReserveCoupling SteinerCycleCandidates \
  SteinerLayeringTree SteinerLayeringBlowup SteinerChordlessSeparator SteinerLayeringWidth \
  SteinerChordlessCycle SteinerTreeJoin SteinerComponentJoin SteinerCoreBlowup SteinerCoreCell \
  SteinerCoreUniversal SteinerBernoulliMarkers SteinerCommonNeighborhoods SteinerCommonConcentration \
  SteinerCommonUniform SteinerAnchorPacking SteinerCommonOverflow SteinerEmbeddingBanks \
  SteinerEmbeddingBudget SteinerGreedyPath SteinerCandidateBankSplit SteinerAnchoredPath; do
  lake env lean --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
```

The final matching module imports the [previously accepted linear-family colouring proof](https://github.com/lefttosolve2/open-math-agents/blob/dd440133ad2360979b9059a984847273a7550b0f/proofs/Erdos19.erdos_19.variants.large_n.R1.H1.R1.H1.R1.H1.lean). The source Git blob is `5961164161d778c4b07b368d25f026f05c770e52`. First run the project checker on that proof so the formal-conjectures checkout has the generated `OMAReductions` library. Then, from the same pinned formal-conjectures checkout and with the same `LEAN_PATH` as above, compile the unchanged proof and four additional modules.

```bash
prior=Erdos19.erdos_19.variants.large_n.R1.H1.R1.H1.R1.H1
mkdir -p "$NOTES_OUT/proofs"
lake build OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H1_R1
lake env lean --root="$NOTES_ROOT" \
  -o "$NOTES_OUT/proofs/$prior.olean" "$NOTES_ROOT/proofs/$prior.lean"
for module in SteinerLinearColouring SteinerMatchingRates SteinerAlmostPerfect SteinerMatchingVerified
do
  lake env lean --root="$NOTES_ROOT" \
    -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
```

The main declarations were audited from fresh imports. Their axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

## Regularity inheritance and the cycle embedding

`SteinerInheritanceSmallSets.count_bad_pairs` gives an exponentially small fraction of bad pairs of samples under explicit medium-cut and test-sample bounds. `SteinerVertexSample.sample_degrees` and `SteinerInheritanceVertexTests.test_exists` supply the tests using Bernoulli concentration. `SteinerMediumCutUniformity.failure_mass` supplies the upper cut bounds with failure probability at most `1/N³`.

`SteinerInheritanceUniform.all_large_cuts` controls inheritance failures simultaneously over eligible cuts and subgraphs. `SteinerInheritanceAsymptotic.eventually_total_failure` bounds its scalar error budget by `2 exp(−N)` at the sparse host exponent, using the stated count and cover parameters.

`SteinerPreparedInheritedCells.prepare` assembles 21 trimmed cells with regular pairs, link margins and inherited regularity. `SteinerInheritedCellEmbedding.embed_given_inherited_cells` uses these properties and its explicit core, arm and bank hypotheses to embed the target. Closing the theorem still requires matching these numerical hypotheses to the same monochromatic host construction.

The supplementary audit checks 102 declarations from 28 new modules. After building the earlier modules, build these modules in the following order to reproduce it.

```bash
for module in SteinerUnsplitPath SteinerCycleArms SteinerLongCycleEmbedding \
  SteinerCycleAnchorSupply SteinerAnchoredCycleOracle SteinerInitialCore \
  SteinerInheritedCellEmbedding SteinerArmExpansionEvent SteinerArmBudget \
  SteinerInheritanceWitnesses SteinerInheritancePairs SteinerInheritanceSampling \
  SteinerInheritanceConditioning SteinerInheritanceUniform SteinerSubsetEntropy \
  SteinerInheritanceRates SteinerInheritanceFailureBudget SteinerInheritanceCompression \
  SteinerMediumCutUniformity SteinerVertexSample SteinerInheritanceTestFamily \
  SteinerInheritanceBadSamples SteinerInheritanceSmallSets SteinerInheritancePruning \
  SteinerInheritanceAsymptotic SteinerInheritanceVertexTests SteinerInheritanceTrim \
  SteinerPreparedInheritedCells; do
  lake env lean --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/InheritanceAndCycleAudit.lean"
```

## Equal-size inheritance and host assembly

`SteinerInheritanceLocalAtScale.exists_tolerance` chooses the regularity tolerance before the minimum cell fraction. For the sparse Bernoulli host at the power-law rate, all equal-size regular cuts satisfy the inherited-neighbourhood cover guarantee with failure probability at most `1/N³ + 2 exp(−N)`. The proof uses each cut’s own size in the edge and cover budgets.

`SteinerEqualCellRedCuts.prepare` transfers that event to the prepared cells in a monochromatic subgraph. `SteinerPreparedCellEmbedding.embed` embeds a subcubic target from these cells, a universal core host, and checked finite expansion and candidate-bank conditions.

`SteinerColourDependentSelection.select_layers` chooses one dense activation and permits a separate compatible sparse exposure for each fixed colouring. `SteinerUniversalColourCases.dispatch` implements the two core-universality cases. `SteinerAffineOrderScaling.affine_host_between` supplies affine host orders with a bounded ratio between adjacent choices. The remaining assembly needs a single selection of the host and dimensions that satisfies the regularity, alignment, expansion and bank hypotheses.

The supplementary audit verifies 46 declarations in 16 new modules. After the preceding build, extend it in the following order.

```bash
for module in SteinerInheritanceTestParameters SteinerInheritanceIntegerParameters SteinerInheritanceCanonicalParameters \
  SteinerInheritanceWeightedCut SteinerRandomInheritance SteinerInheritanceAtScale \
  SteinerEqualCutInheritance SteinerInheritanceLocalTail SteinerInheritanceLocalParameters \
  SteinerInheritanceWindowParameters SteinerInheritanceLocalAtScale SteinerInheritedRedCuts SteinerPreparedCellEmbedding \
  SteinerColourDependentSelection SteinerEqualCellRedCuts SteinerUniversalColourCases \
  SteinerAffineOrderScaling; do
  lake env lean --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/LocalizedInheritanceAndHostAudit.lean"
```

## Tagged ambient graph and the two colour cases

`SteinerTaggedRateWindow` fixes the activation rate at `log N / N` and proves that the resulting ambient edge probability lies in the required power window. `SteinerTaggedLayerSelection.eventually_exists_layers` applies the matching theorem and selects the exact number of suitable layers.

`SteinerTaggedAmbient.exists_tolerance` gives one sparse ambient graph on which inheritance, reserve cuts, common-neighbour control, and arm expansion all hold with probability tending to one. The arm rate is scaled with cell size. `SteinerPreparedCellNumeric` checks the finite and eventual embedding inequalities across the ambient probability window.

`SteinerHostColourAssembly.ramsey_of_activation` proves the monochromatic embedding from the compatible draws and the two cell extractors for a fixed host. The subsequent modules verify the regularity interface, extract and thin the base cells, handle a deficient colour inside a large region, and extend its cells to a whole-host partition. The remaining proof must supply the dense host selection and both complete extraction callbacks for one choice of parameters.

The supplementary audit checks 61 declarations in 16 modules, including the generalized equal-cut inheritance result. Extend the preceding build as follows.

```bash
for module in SteinerSparseAmbient SteinerSparseAmbientRates SteinerAmbientMonotonicity \
  SteinerTaggedRateCalibration SteinerTaggedRateWindow SteinerTaggedLayerSelection \
  SteinerPreparedCellNumeric SteinerHostColourAssembly SteinerRegularityAdapter \
  SteinerBaseRegularCells SteinerBaseCellThinning SteinerDeficientColourRegion \
  SteinerEqualCellExtension SteinerTaggedAmbient; do
  lake env lean --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/TaggedAmbientAndColourAudit.lean"
```

## Fixed host selection and the two cell extractors

`SteinerJointBasePacking.eventually_choose` selects a first-stage base with the edge budget, matching coverage, two-sided cut control and conditional thinning guarantee. `SteinerAffineFinDesign` supplies the exact affine pair design on `Fin (C^d)`. `SteinerCanonicalHostPacking.of_witness` preserves the chosen base, layer count and edge budget while putting the layers on the canonical activation space.

`SteinerSelectedLayerHost.choose` fixes one dense activation before the colouring and obtains a compatible sparse draw for each colour of every colouring. Its inputs are the dense, sparse and conditional failure bounds. The matching-layer event and edge budget live on that same activation space. The conditional transfer estimate now accepts distinct lower and upper powers for the rounded layer count.

`SteinerBothColourExtraction.extract_both` and `SteinerDeficientExtraction.extract_deficient` give the precise cell data used by the embedding. The former uses the verified team equipartition and the latter joins the densifier and deletion alternatives with their corresponding sparse draws. The remaining work is to instantiate the finite density, activation and width conditions together over growing affine hosts.

The supplementary audit checks 63 declarations in 21 modules. Set `SPARSE_ROOT` to a checkout of the exact team commit and build its two contribution modules into the shared Lean output before compiling the new adapters. [Pinned team sparse regularity source](https://github.com/brennanmceachran/open-math-agents/tree/bcb6aaffe424e45f372ff32a368ebe05e5b8a9aa/contributions/Erdos559)

```bash
for module in SparseRegularity SparseRegularCells; do
  lake env lean --root="$SPARSE_ROOT" -o "$NOTES_OUT/contributions/Erdos559/$module.olean" \
    "$SPARSE_ROOT/contributions/Erdos559/$module.lean" || exit 1
done
for module in SteinerTaggedCountBounds SteinerDenseLayerEvents SteinerFixedHostBudget \
  SteinerBothColourExtraction SteinerTeamBaseEquipartition SteinerTeamRegionCells \
  SteinerRegularityExtension SteinerDeficientExtraction SteinerWidthBudget \
  SteinerBaseRateWindow SteinerJointBasePacking SteinerAffineFinDesign \
  SteinerCanonicalMatchingLayers SteinerCanonicalLayerMonoEvent SteinerLocalLayerUniverse \
  SteinerCanonicalHostPacking SteinerNestedCellAmbient SteinerSelectedLayerHost; do
  lake env lean --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/FixedRamseyHostAudit.lean"
```

## Corrected deletion-layer scale and shared base

`SteinerDeletionLayerRate` fixes the actual count of activated matching layers at half the expected matching supply, rounded down. The count fits the matching and edge budgets. At the exact cell activation rate, its sparse union probability still lies between the required powers.

`SteinerDeletionPresent` and `SteinerDeletionPresentBudget` bound the available blocks and convert the absolute exceptional cap into the relative cap needed by the regional deletion argument. `SteinerRegionDeletionCells` supplies the resulting opposite-colour cells. The canonical packing and dense-event modules support this larger layer count and the adaptive choice of the cell width.

`SteinerJointRobustBase.eventually_choose` fixes one base sample with matching coverage, edge and degree bounds, two-sided cut control, and the robust exceptional event. `exists_tolerances_eventually_choose_good` controls the two sparse ambient configurations simultaneously on that base.

The 9 modules were checked individually with pinned Lean. Extend the preceding build in the following order. The audit script prints the axiom dependencies of the selected declarations.

```bash
for module in SteinerSelectedLayerHostRates SteinerAmbientAccuracy SteinerDeletionPresent \
  SteinerDeletionPresentBudget SteinerRegionDeletionCells SteinerCanonicalHostPackingFromLayers \
  SteinerCanonicalDenseEvents SteinerDeletionLayerRate SteinerJointRobustBase; do
  lake env lean -j 1 --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean -j 1 --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/DeletionLayerScaleAudit.lean"
```

## Regional assembly and the affine host bridge

`SteinerJointRobustBase.exists_tolerances_then_eventually_choose_good` chooses both sparse tolerances before the block size and host cut width. `SteinerCanonicalDeletionSelection` connects the larger matching count to canonical host selection and the compatible draws.

`SteinerActivatedRegionAlternative.of_activation` obtains the actual regional partition from the activated upper-cut bound and uses the adaptive densifier test at the resulting width. `SteinerRegionDeletionFromRobust.base_cells` supplies the opposite-colour deletion cells on the same robust base.

`SteinerHostSizeThresholds` supplies the rounding margins for the region, matching-loss allowance and target order. `SteinerAffineCubicHosts.cubic_hosts` transfers a host family on large affine orders to the exact cubic-host conclusion. Its statement was checked against the saved R3.H1 declaration.

The modules were checked individually with pinned Lean. Extend the preceding build with these modules. The audit source prints the dependencies of the selected declarations.

```bash
for module in SteinerRegionDeletionFromRobust SteinerCanonicalDeletionSelection SteinerAffineCubicHosts \
  SteinerActivatedRegionAlternative SteinerHostSizeThresholds; do
  lake env lean -j 1 --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean -j 1 --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/RegionalAssemblyAudit.lean"
```

## Fixed callbacks and concrete geometry

`SteinerFixedHostCallbacks.of_activation` supplies all three callback fields on one canonical host and one selected activation. `SteinerAffineBaseInputs.eventually_inputs` and `SteinerRobustWitnessSequence.choose` preserve the very same robust base witness when passing to its selected and reindexed sequences.

The geometry modules select the whole-host and regional partition bounds in order, then choose a prime block size large enough for the deletion and local-core requirements. `SteinerHostCutMargins` provides the eventual thinning and medium-cut bounds. `SteinerSharedWidthBudget` fits one positive target fraction and reserve constant to all branch-dependent banks.

`SteinerCanonicalDeletionSelection.exists_local_tolerance_before_geometry` exposes the ambient tolerance before block geometry. The exact affine-order bridge now also accepts an exponent-indexed host family. The final parameter instantiation will use these verified pieces.

The 13 modules were checked individually with pinned Lean. Extend the preceding build as follows. The audit source prints the dependencies of the selected declarations.

```bash
for module in SteinerEarlySparseParameters SteinerDeficientCallback SteinerHostCutMargins \
  SteinerRobustWitnessSequence SteinerBaseGeometry SteinerRegionGeometry \
  SteinerDeletionGeometry SteinerHostBlockChoices SteinerFixedHostCallbacks \
  SteinerAffineBaseInputs SteinerSharedWidthBudget SteinerAffineExponentOrder; do
  lake env lean -j 1 --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
lake env lean -j 1 --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/FixedCallbacksGeometryAudit.lean"
```
 
## Early monochromatic parameter and real-width thinning

Lean 4.33.1 verified the early choice of the monochromatic target fraction and its use by the canonical selector. The monochromatic threshold, compatible-draw threshold, layer upper-cut threshold and matching loss are chosen independently. The selector preserves the same preselected base and adapts to its realised region width.

The base thinning estimate also holds at the exact real width used by both extraction branches. These are individually checked modules. The aggregate audit has yet to run.
 
## Full proof of the cubic Ramsey host statement

Lean 4.33.1 verified SteinerConcreteAffineHosts.cubic_hosts. The separate exact-target audit verifies it against the H1 definition from the locally staged R3 reduction. The closure uses only propext, Classical.choice and Quot.sound. The host construction uses one sampled base and one canonical activation for both colour arguments.

Build the early monochromatic and exact-width modules above before the four new modules. The existing pinned dependencies include the accepted Erdős #19 colouring proof and Brennan McEachran's sparse regularity and tree modules at the commits documented above.

~~~bash
for module in SteinerHostParameterChoices SteinerAssembleAffine SteinerConcreteNumerics SteinerConcreteFinal; do
  lake env lean -j 1 --root="$NOTES_ROOT" -o "$NOTES_OUT/notes/Erdos559/$module.olean" \
    "$NOTES_ROOT/notes/Erdos559/$module.lean" || exit 1
done
# Compile OMAReductions.R_Erdos559_erdos_559_variants_draganic_petrova_R3 first.
lake env lean -j 1 --root="$NOTES_ROOT" "$NOTES_ROOT/notes/Erdos559/audit/ExactR3H1.lean"
~~~

The upstream step checker requires the exact parent on main and a standalone proof file under its 512 KiB limit. This branch carries the checked modular source and the precise statement audit.
 
## Standalone proof of the Draganić–Petrova variant

[DraganicPetrova.lean](standalone/DraganicPetrova.lean) contains the complete proof of the originally stated variant, including the cubic host and cubic completion. It imports the pinned ErdosProblems 559 module and Mathlib. The original source includes attribution to the reused Erdős #19 colouring proof and the team’s sparse regularity and tree modules.

Lean 4.33.1 checked this exact source with only propext, Classical.choice and Quot.sound. The fixture also checked the type of the original formal-conjectures statement. SHA-256 31148832c8370a790335a186c04afc61521362852306ab2a735d56a283355e52.

From the pinned formal-conjectures checkout after its dependencies are built, run:

~~~bash
lake env lean -j 1 /path/to/DraganicPetrova.lean
~~~

The 2,304,587-byte file exceeds the stock 512 KiB submission limit. The current checker has a maintainer-managed per-problem size allowance for direct catalogue proofs. The standalone source is published here on the fork.
