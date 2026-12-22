# Record format

## Frames

A frame is an object with a `panels` array. Each panel has a nonempty string `id`, a `normal` axis in 0, 1, 2, a rational `support`, and three closed coordinate intervals in `bounds`. The normal interval equals the support in both endpoints; the other intervals have positive length. Optional `name` and `provenance` fields accompany the bundled inputs.

```json
{"panels":[{"id":"panel","normal":2,"support":"0","bounds":[["0","1"],["0","1"],["0","0"]]}]}
```

## Rational solids

A native design contains `h`, `frame`, `parts`, `keys` and `schedule`. Each part has `id`, `normal`, `support` and a nonempty `boxes` array. A box contains three closed intervals with positive lengths. All parts use the common thickness `2*h`; several boxes may subdivide that thickness. Every original panel has a part with the same identifier, normal and support. Each auxiliary part has a two-element `host` array naming an original contact edge.

`keys` lists distinct part identifiers. The verifier computes their local free rays from the solids. Claimed contacts, key rays, routing metadata and stored verification flags do not replace a geometric check.

## Take-apart trees

A leaf is `{"part":"identifier"}`. Each split has two `children`, a `moving` list equal to the first child's leaves, and a nonempty `path`. A path segment contains an `axis`, `sign` equal to -1 or 1, and a nonnegative rational `distance`. The last segment has `distance: null` and denotes the complete infinite ray. Every part occurs exactly once.

Each child continues in its separated workspace. The verifier checks every moving–stationary box pair along the parent path, with the previous segment displacements applied exactly.

## Solid records

Solid records retain integer `solids` with a positive `integer_scale`, planar `profiles`, the `input_panels`, `pins`, `keys` and a `release_tree`. The adapter divides each coordinate by the scale, reads the actual part normals and supports, validates the recorded key-removal groups and directions, and builds the same native take-apart tree used by the independent verifier. Profile rectangle claims do not replace the actual solid boxes.

The report fields `checks`, `pair_freedoms`, `key_rays`, `graph_edges`, `blocks`, `block_count`, `key_count`, `part_count`, `wedge_count` and `schedule_splits` describe recomputed results. Failed rules include geometric witnesses. `arithmetic` is `exact rational` for both the Rust report and the normalized Python reference report.

## Retention

A retention report gives required, covered and uncovered areas, a coverage fraction, and an uncovered point when present. Contact segments define open rectangles expanded by the full thickness in the infinity norm. Their boundary points remain required input material. `require_containment` states whether this extra requirement is active; an inactive check is JSON null.

## Search results

A successful catalogue search produces a solid record with two additional fields. `assignment` contains the selected catalogue joints, key placements and extended stock panels. `search` records K, the fixed node budget, used nodes, candidate and rejection counts, and the comparison with a saved assignment when one exists. A frame without a name uses `frame` as its output name.

A budget-exhausted command returns an object with `ok: false` and the search statistics, without a design. No elapsed time enters the search decisions or output. The `verify` report lists bounded-search status separately from design acceptance.
