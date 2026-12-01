# Perfect matchings on the 52-vertex counterexample

`G52Covers.exact_index` proves that four is the smallest number of perfect matchings covering every edge of `OMA.PetersenDisproof.G52`. The four explicit matchings cover all 78 edges. `G52Covers.six_double_cover` gives six perfect matchings covering every edge exactly twice, using the catalogue definition `BergeFulkersonConjecture.IsPerfectMatchingCover`. These formalize known results for this graph. [Goedgebeur et al., §5.5](https://arxiv.org/html/2608.10028v4#S5.SS5)

Each row in the certificate tables gives the mate of each of the 52 vertices. Lean checks adjacency, the involution condition and every required multiplicity. For the lower bound, a cover by three matchings would send the three edges at every vertex bijectively to one fixed Petersen star. The original obstruction on this particular graph rules this out. The proof uses the graph and obstruction from upstream blob `2329432e2442e08401f9893f15c080408ed77122`. [Upstream Lean source](https://github.com/lefttosolve2/open-math-agents/blob/b1915d4f69eec3abdc15ee71a7f96b95d1b6fc79/proofs/PetersenColoringConjecture.petersen_coloring_conjecture.lean)

## Rechecking

Run the following from the formal-conjectures checkout pinned at `9097e2f90e66` with its dependencies available. Set `NOTES` to an absolute path to this proof-notes checkout. The Git command extracts the original counterexample byte for byte under a Lean-compatible module name.

```bash
CHECK=$(mktemp -d)
git -C "$NOTES" cat-file blob 2329432e2442e08401f9893f15c080408ed77122 > "$CHECK/G52Reference.lean"
cp "$NOTES/notes/BergeFulkerson/G52/G52MatchingIndex.lean" "$CHECK/"
cp "$NOTES/notes/BergeFulkerson/G52/Audit.lean" "$CHECK/"
lake build FormalConjectures.Wikipedia.PetersenColoringConjecture FormalConjectures.Wikipedia.BergeFulkersonConjecture
export LEAN_PATH="$CHECK${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$CHECK" -o "$CHECK/G52Reference.olean" "$CHECK/G52Reference.lean"
lake env lean --root="$CHECK" -o "$CHECK/G52MatchingIndex.olean" "$CHECK/G52MatchingIndex.lean"
lake env lean --root="$CHECK" "$CHECK/Audit.lean"
```

All three reported declarations use only `propext`, `Classical.choice` and `Quot.sound`.
