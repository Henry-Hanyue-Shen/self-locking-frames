# Self-locking frames

Self-locking frames provides Lean proofs, exact Rust geometry and saved design records for *Designing Self-Locking Orthogonal Panel Frames with the Fewest Keys* by Henry H. Shen and Yi'ou Yu, submitted to *Computer-Aided Design*. The Main Theorem states that the minimum number of keys is the number of biconnected blocks of the contact graph. Bridges count as blocks; a single panel needs no key. Version 1.0.0 is archived on Zenodo at [doi:10.5281/zenodo.25544180](https://doi.org/10.5281/zenodo.25544180), and [doi:10.5281/zenodo.25544179](https://doi.org/10.5281/zenodo.25544179) always resolves to the latest version.

The Rust construction reproduces all eight saved outputs and the paper table. The independent verifier checks all sixteen saved designs. Solid finishing reproduces all eight designs from saved joint assignments. Deterministic catalogue search also finds an accepted design for every bundled frame within 20,000 nodes.

## Quick start

Run from the repository directory:

```sh
cargo build --release --locked -j 12
./target/release/self-locking-frames construct data/frames/closedbox.json > construction.json
./target/release/self-locking-frames verify-design construction.json
./target/release/self-locking-frames verify-design data/designs/solid/closedbox.json
./target/release/self-locking-frames solid --search pinwheel_cage --k 12 --budget 20000 > searched.json
./target/release/self-locking-frames verify-design searched.json
./target/release/self-locking-frames table
./target/release/self-locking-frames verify
```

`verify` writes [docs/VERIFY.md](docs/VERIFY.md) and returns 0 when all implemented comparisons pass. It checks the saved records, all regenerated outputs, the search results, graph data and paper table. A differing saved assignment is reported separately from geometric acceptance.

Build the formal project using the instructions in [lean/README.md](lean/README.md).

## Requirements

- Rust 1.85 or later and a C linker. The crate was tested with Rust 1.94.1.
- Lean 4.30.0 and the pinned Mathlib dependencies for the formal project.

Rust execution needs no Python installation or network access. Cargo accepts `--offline` when the locked dependencies are cached. Geometry commands run on one CPU thread. Use `-j 12` or fewer for Cargo and `--test-threads 12` or fewer for tests.

## Paper outputs

| Frame | Original panels | Blocks | Keys | Parts | Construction boxes |
|---|---:|---:|---:|---:|---:|
| Closed box | 6 | 1 | 1 | 7 | 244 |
| Open box | 5 | 1 | 1 | 6 | 157 |
| Shelf unit | 6 | 1 | 1 | 7 | 215 |
| Cabinet | 12 | 1 | 1 | 13 | 1092 |
| Pinwheel | 6 | 1 | 1 | 7 | 249 |
| Stepped wall | 6 | 1 | 1 | 7 | 171 |
| Bowtie | 5 | 2 | 2 | 7 | 115 |
| Staircase | 4 | 3 | 3 | 7 | 68 |

`table` recomputes these rows from the input frames and construction. The saved solid designs use thickness delta/12, except Bowtie at delta/16, where delta is the smallest positive gap between consecutive distinct input coordinates on an axis. All fifty solid input panels pass retention of their closed input rectangles outside the open thickness strips.

## Commands

| Subcommand | Purpose |
|---|---|
| `verify-design <record>` | Recompute geometry checks and optimal key count. Solid records also require input-material retention. |
| `construct <frame>` | Construct rational solids, routing data and a complete take-apart tree without joint-assignment search. |
| `solid <frame>` | Regenerate a bundled solid design from its saved assignment, including the cyclic exterior-port construction for Pinwheel. |
| `solid --search <frame>` | Search catalogue assignments, stock extensions and take-apart trees with a deterministic node budget. |
| `blocks <frame>` | Compute the contact graph, its biconnected blocks and the optimal key budget. |
| `table` | Print the eight construction rows as CSV. |
| `verify` | Compare generated records, hashes, reports, graphs and the paper table with `reference/`; write `docs/VERIFY.md`. |

Input commands accept `-` for JSON on standard input. `solid`, `table` and `verify` accept `--root PATH`; the default is the current directory. `solid` also accepts a bundled frame name, such as `closedbox`. Search accepts `--k K` and `--budget N`; defaults are the frame's catalogue scale and 20,000 nodes. Outputs go to standard output except the verification document. `--help` lists the syntax.

`verify-design --retain-input` also requires retention for a native rational-box record. `--model-only` selects the mathematical model without this extra requirement. The report always states the selected mode. The saved simultaneous profiles preserve supports and contacts while relocating material, so their standard checks use the mathematical model. Their retention check fails when explicitly requested.

## Data layout

| Location | Contents |
|---|---|
| `lean/` | Formal project and build instructions. |
| `src/`, `tests/` | Rust construction, verifier, graph routines, solid finishing and tests. |
| `data/frames/` | Eight exact input frames and their source provenance. |
| `data/designs/construction/` | Eight simultaneous construction records. |
| `data/designs/solid/` | Eight final solid-panel records. |
| `reference/` | Python output records, recomputed reports, record hashes, paper counts and saved solid assignments. |
| `docs/` | Record format, solid-generation scope and computed comparison results. |

Build products are ignored. Saved reference records are inputs to comparisons; the simultaneous constructor does not load them. It carries optional provenance from the input frame into its output.

## Data sources

The records and frames accompany the submitted manuscript. The saved designs and `reference/` records define the reproduction targets. `reference/manifest.json` records their canonical SHA-256 hashes. Canonical JSON sorts object keys, uses compact separators and excludes the terminal newline. Array order is preserved.

The embedded construction reports contain the mathematical-model checks. Separate Python reference reports state the retention mode explicitly. The source provenance accompanies each record.

## Methods and numerical conventions

All coordinates and geometric decisions use arbitrary-precision rational numbers. Integer JSON numbers and rational or decimal strings are accepted. Binary floating-point JSON coordinates are rejected. `h` is half the common thickness; retention strips have width `epsilon = 2*h`. SHA-256 binds record bytes and is separate from the geometry checks.

The verifier derives contacts from the complete box unions. It checks full-thickness fibres, connected profile interiors, disjoint interiors, positive-area edge contacts, strict nonedge separation, real-joint freedoms, wedge hosts, local locking, unique key rays, key shape, closed key fronts, optimality and all finite and infinite path segments. Retention uses a rational arrangement that includes edges and vertices, so uncovered boundary material fails even when its area is zero.

Contact enumeration uses pairwise rectangle comparisons. Tarjan's edge-stack traversal is linear in the graph's vertices and edges. Label indexing and canonical output sorting are separate. The geometric construction uses deterministic block orders, separated leads, pole moves and nested combs. See [docs/FORMAT.md](docs/FORMAT.md) and [docs/SOLID.md](docs/SOLID.md).

All eight searches finish within the default 20,000-node budget. They use K=3 for six frames, K=4 for Bowtie and K=12 for Pinwheel. The node counts are 125 for Closed box, 125 for Open box, 223 for Shelf unit, 11,580 for Cabinet, 174 for Pinwheel, 212 for Stepped wall, 79 for Bowtie and 55 for Staircase. Seven assignments equal the saved assignments; Staircase uses different key numbering. Every finished search design passes all checks, has exactly b(G) keys and uses the paper thickness. No generation stage for these eight frames remains unported.

Search counts recursive states, layout requests, candidate sign choices and ray-direction trials. It uses no wall-clock cutoff. If a smaller budget is exhausted, the command reports its count and returns 1 without a design; `solid <frame>` remains available for a bundled frame. The search covers the catalogue's fixed stock-extension template for 2 through 20 panels. A failed bounded search does not establish that a frame has no design.

## Tests and citation

```sh
cargo test --locked -j 12 -- --test-threads 12
```

Tests compare every saved verifier report, all construction records and hashes, eight solid finishing records, the paper table, deterministic searches and budget exhaustion. Small tampered records exercise every verifier rule, including closed-boundary retention and arbitrarily distant collisions.

Citation metadata are in [CITATION.cff](CITATION.cff). The code and bundled records use [the MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Dependency terms are in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
