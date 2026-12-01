# Perfect-matching covers across a two-edge cut

Delete edges *ab* and *cd* from disjoint graphs, then add the links *ac* and *bd*. If two families of *k* perfect matchings cover their graphs and use the deleted edges equally often, their union across this cut admits a cover by *k* perfect matchings. The proof pairs the matchings that use the deleted edges and separately pairs the ones that avoid them. Each new matching takes both links in the first case and neither in the second. [Background on cubic matching covers](https://arxiv.org/abs/0904.1296)

`SplicedCovers.splice_exact` gives the same conclusion for exact multiplicities. If every edge of each input is covered exactly *r* times, every edge of the join is also covered exactly *r* times. This includes Berge–Fulkerson double covers by six perfect matchings.

`SplicedCovers.insert_diamond` specializes the construction to an edge of a finite cubic simple graph and a marked edge of the complete graph on four vertices. Deleting the marked edge from the latter leaves a diamond. Of the original covering matchings, at least one uses the chosen edge and at least two avoid it: at either endpoint, the other two incident edges must be covered by distinct matchings. This permits matching the multiplicities with the three one-factors of the complete graph. If the base graph has a five-cover, the enlarged graph has a five-cover. `insert_diamond_double` likewise preserves a six-matching double cover.

## The converse

When the first graph has finitely many vertices of even order, the matching multiplicity condition on the removed edges is both necessary and sufficient. Every perfect matching in the join uses both crossing edges or neither: vertices paired within the first graph account for an even number of vertices. Restore the removed edges precisely for the matchings that cross. The two projections are perfect matchings and recover the same multiplicity on the marked edges. The right-hand graph can be infinite.

`CutCoverCriterion.cover_iff` gives the equivalence for ordinary covers of size *k*. `CutCoverCriterion.exact_iff` proves that the join has an exact *r*-fold cover by *k* perfect matchings if and only if both graphs have such covers. This applies in particular to double covers by six perfect matchings.

## Rechecking

Use the formal-conjectures checkout pinned at `9097e2f90e66` and its cached dependencies. Set `NOTES` to an absolute path to this proof-notes checkout. Run these commands from the formal-conjectures checkout.

```bash
CHECK=$(mktemp -d)
cp "$NOTES/notes/BergeFulkerson/TwoEdgeJoin/"*.lean "$CHECK/"
lake build FormalConjectures.Wikipedia.BergeFulkersonConjecture
export LEAN_PATH="$CHECK${LEAN_PATH:+:$LEAN_PATH}"
for module in TwoEdgeJoin CoverAlignment DiamondPalette SplicedCovers CutParity CutProjection CutCoverCriterion; do
  lake env lean --root="$CHECK" -o "$CHECK/$module.olean" "$CHECK/$module.lean" || exit 1
done
lake env lean --root="$CHECK" "$CHECK/Audit.lean"
```

All thirteen audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.
