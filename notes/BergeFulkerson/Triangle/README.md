# Perfect matchings after expanding a vertex to a triangle

A smallest counterexample to the five-perfect-matching cover conjecture cannot contain a triangle whose three vertices have distinct neighbours outside it. Contracting such a triangle gives a simple cubic bridgeless graph with two fewer vertices. In the three-edge-colourable case its colour classes yield a five-cover. Otherwise it has a five-cover by minimality. Lifting that cover contradicts the choice of counterexample. The distinct-neighbour condition is part of the checked theorem, `TriangleMinimal.covered_of_attached_triangle`.

Replacing a degree-three vertex by a triangle attaches one of its original neighbours to each triangle vertex. Every perfect matching of the original graph lifts to the expansion. If the matching used the edge to neighbour i, the lifted matching uses spoke i and joins the other two triangle vertices. This rule preserves all the edge multiplicities of a covering family. A cover by three matchings also descends to the original graph. [Mazzuoccolo and Mkrtchyan, *Expanding vertices to triangles in cubic graphs*](https://arxiv.org/abs/2504.19201)

`BergeTriangleExamples.every_even_order` applies these facts to the [52-vertex example](../G52/README.md). For every natural number *t*, it produces a graph on 52 + 2*t* vertices obtained by *t* expansions from that graph. It proves cubicity, bridgelessness, the absence of a three-colouring of the line graph, a least perfect matching cover size of four and a six-matching cover in which each edge belongs to exactly two matchings. The construction provides examples satisfying the hypotheses of the open Berge conjecture.

| Declaration | Result |
| --- | --- |
| `TriangleLift.project_edge` | Each expanded edge has a fixed original edge with identical membership across lifted matchings. |
| `TriangleCovers.lift_cover` and `lift_exact` | Ordinary perfect-matching covers and exact multiplicities transfer to the larger graph. |
| `TriangleDescent.three_cover_descends` | A three-matching edge cover projects back to a three-matching edge cover, including for nonspanning matchings. |
| `TriangleDegree.cubic` and `order` | Outside degrees are preserved, the triangle vertices have degree three, and the vertex count increases by two. |
| `CoverBridgeless.of_exact_cover` | In a finite graph, a family of *k* perfect matchings covering every edge exactly *r* times forces bridgelessness when 0 < *r* < *k*. |

## Rechecking

Follow the [G52 build instructions](../G52/README.md) using the pinned formal-conjectures checkout. Keep `NOTES`, `CHECK` and `LEAN_PATH` from that build. The following commands compile the triangle modules and check their axioms from a fresh import.

```bash
for module in TriangleLift TriangleDescent TriangleDegree NoThreeColor CoverBridgeless TriangleCovers G52TriangleFamily BridgeDescent TriangleContraction TriangleMinimal; do
  cp "$NOTES/notes/BergeFulkerson/Triangle/$module.lean" "$CHECK/"
  lake env lean --root="$CHECK" -o "$CHECK/$module.olean" "$CHECK/$module.lean" || exit 1
done
cp "$NOTES/notes/BergeFulkerson/Triangle/Audit.lean" "$CHECK/TriangleAudit.lean"
lake env lean --root="$CHECK" "$CHECK/TriangleAudit.lean"
```

The twelve audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.
