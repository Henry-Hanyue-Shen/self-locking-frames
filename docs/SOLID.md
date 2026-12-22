# Solid design generation

`solid <frame>` regenerates all eight final records from the saved joint assignments in `reference/solid_inputs.jsonl`. It checks the requested input rectangles, constructs Pinwheel's cyclic exterior ports and exterior key when needed, and computes the finishing operations. Each output equals its saved reference record field for field.

The finishing operations fill each forward key fibre to a common front plane, extend it past obstacles in its transverse projection, and give nonhost panels a clearance of epsilon/160. Bowtie and Stepped wall regain required input material; Stepped wall also trims conflicting stock extensions. Exact grid unions coalesce the final profiles and choose a common integer scale. The independent verifier checks the result, and every complete translation ray is recomputed.

## Catalogue search

`solid --search <frame> --k K --budget N` searches from the input rectangles. It enumerates closed and open T joints and half-laps, searches mortise stock extensions, tries cyclic ownership and panel-peeling orders, and backtracks over recursive block splits. Each block receives a closed-joint key. Exact local direction masks screen the candidates. A memoized take-apart search tests every moving–stationary pair along complete translation rays, including nonedges. Key removals, finishing and the full verifier determine acceptance.

The node budget is deterministic. A node is charged for a recursive state, layout request, candidate sign choice or ray-direction trial. Cached layout requests still count. A budget of N permits at most N charged nodes. The search uses exact rational comparisons and stable ordering throughout; there is no elapsed-time cutoff. The default is 20,000 nodes. Input frames have 2 through 20 panels. Stock extensions use one quarter of the smallest input coordinate gap, with the extended edges determined by the joint assignment.

The search core reads no saved assignment or design. After generation, the command compares joint choices, key hosts and pulls, and extended stock against `reference/catalogue_assignments.json`. The output contains `assignment` and `search` fields with the comparison and node counts. `verify-design` accepts this output directly. Search equality with a saved assignment is reported separately from geometric acceptance.

## Catalogue parameters

With G the smallest coordinate gap in the extended stock frame, thickness is G/K. The parameter K is 3 for Closed box, Open box, Shelf unit, Cabinet, Stepped wall and Staircase, 4 for Bowtie and 12 for Pinwheel. The accepted thickness is delta/12, except delta/16 for Bowtie, with delta measured on the input frame. A candidate at a different thickness is rejected.

| Frame | K | Nodes | Saved assignment |
|---|---:|---:|---|
| Closed box | 3 | 125 | Equal |
| Open box | 3 | 125 | Equal |
| Shelf unit | 3 | 223 | Equal |
| Cabinet | 3 | 11580 | Equal |
| Pinwheel | 12 | 174 | Equal |
| Stepped wall | 3 | 212 | Equal |
| Bowtie | 4 | 79 | Equal |
| Staircase | 3 | 55 | Different key numbering |

All eight searches finish within 20,000 nodes. Every result has exactly b(G) keys and passes input retention at the paper thickness. All eight finished take-apart trees equal the corresponding saved final trees. Staircase assigns its three keys in a different block order; its geometry and reports consistently use those labels.

## Cyclic exterior ports

Pinwheel uses paired cyclic-overhang profiles, exterior ports and a separate exterior tusk key. The constructor checks the cyclic frame geometry, generates the profiles at the requested thickness and adds the key and its host connections. It then applies the same forward fill, clearance and exact verification as the other designs. Acceptance comes from checking the generated geometry at delta/12. The implementation includes only this exterior-port construction and its required helpers.

## Reproduction

```sh
cargo run --release --locked -j 12 -- solid pinwheel_cage
cargo run --release --locked -j 12 -- solid --search cab1_10 --k 3 --budget 20000
cargo run --release --locked -j 12 -- verify
```

`verify` checks sixteen saved designs, eight simultaneous outputs, eight solid outputs from saved assignments and all eight search results. It returns a nonzero status for a failed implemented comparison. Budget exhaustion is reported with the exact count and the availability of the saved-assignment path. All stages needed for the eight paper frames are implemented.
