# Verification results

Result complete. The command returns 0.

The program uses arbitrary-precision rational arithmetic. Reports compare every check, count, pair freedom, key ray, split count and retention value. Construction records use the mathematical model; solid records also require retention of the input rectangles outside the open thickness strips.

| Family | Frame | Python report | Saved record and hash | Generated record |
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
| solid | pinwheel_cage | equal | equal | equal |
| solid | twostep_sidewall | equal | equal | equal |
| solid | bowtie | equal | equal | equal |
| solid | staircase | equal | equal | equal |

Reports equal 16/16. Saved records and hashes equal 16/16. Construction outputs equal 8/8. Solid finishing outputs equal 8/8. Contact graphs and blocks equal 16/16. Retention passes for 50 solid input panels. The paper table matches all eight rows.

## Comparisons

No differences.

## Catalogue search

The deterministic node budget is 20000 for each frame. Accepted results are independently checked with optimality and input retention at the paper thickness. Search results accepted 8/8. Assignment equality compares the joint choices, key hosts and pulls, and extended stock after sorting records. Tree equality compares the finished take-apart tree. Assignment differences are reported and do not fail acceptance.

| Frame | K | Nodes | Verification | Saved assignment | Saved final tree |
|---|---:|---:|---|---|---|
| closedbox | 3 | 125 | accepted | equal | equal |
| openbox | 3 | 125 | accepted | equal | equal |
| shelf_unit | 3 | 223 | accepted | equal | equal |
| cab1_10 | 3 | 11580 | accepted | equal | equal |
| pinwheel_cage | 12 | 174 | accepted | equal | equal |
| twostep_sidewall | 3 | 212 | accepted | equal | equal |
| bowtie | 4 | 79 | accepted | equal | equal |
| staircase | 3 | 55 | accepted | different | equal |

- staircase: assignment.pins[0].name ("__key1" versus "__key3")

All generator stages needed for the eight paper frames are implemented.

## Reproduce

```sh
cargo run --release --locked -j 12 -- verify
```
