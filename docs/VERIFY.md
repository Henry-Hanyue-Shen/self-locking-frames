# Verification results

Result incomplete. The command returns 1.

The program uses arbitrary-precision rational arithmetic. Reports compare every check, count, pair freedom, key ray, split count and retention value. Construction records use the mathematical model; solid records also require retention of the input rectangles outside the open thickness strips.

| Family | Frame | Python report | Published record and hash | Generated record |
|---|---|---|---|---|
| construction | closedbox | equal | equal | equal |
| construction | openbox | equal | equal | equal |
| construction | shelf_unit | equal | equal | equal |
| construction | cab1_10 | equal | equal | equal |
| construction | pinwheel_cage | equal | equal | equal |
| construction | twostep_sidewall | equal | equal | equal |
| construction | bowtie | equal | equal | equal |
| construction | staircase | equal | equal | equal |
| solid | closedbox | equal | equal | equal |
| solid | openbox | equal | equal | equal |
| solid | shelf_unit | equal | equal | equal |
| solid | cab1_10 | equal | equal | equal |
| solid | pinwheel_cage | equal | equal | unresolved |
| solid | twostep_sidewall | equal | equal | equal |
| solid | bowtie | equal | equal | equal |
| solid | staircase | equal | equal | equal |

Reports equal 16/16. Saved public records and hashes equal 16/16. Construction outputs equal 8/8. Solid finishing outputs equal 7/8. Contact graphs and blocks equal 16/16. Retention passes for 50 solid input panels. The paper table matches all eight rows.

Original construction byte hashes equal 0/8. Public records change key labels, schema and routing field names, provenance paths and the arithmetic label. Geometry, schedules and rational coordinates are retained. Both original and public hashes are in `reference/manifest.json`.

## Open comparisons

- construction closedbox original_sha256 differs after public metadata and identifier changes
- construction openbox original_sha256 differs after public metadata and identifier changes
- construction shelf_unit original_sha256 differs after public metadata and identifier changes
- construction cab1_10 original_sha256 differs after public metadata and identifier changes
- construction pinwheel_cage original_sha256 differs after public metadata and identifier changes
- construction twostep_sidewall original_sha256 differs after public metadata and identifier changes
- construction bowtie original_sha256 differs after public metadata and identifier changes
- construction staircase original_sha256 differs after public metadata and identifier changes
- solid pinwheel_cage: Pinwheel exterior-port generation is not ported. Its saved solid design is available for verify-design.
- solid catalogue assignment and take-apart search are not ported; seven outputs are finished from saved joint assignments

## Reproduce

```sh
cargo run --release --locked -j 12 -- verify
```
