# Self-locking frames

Self-locking frames provides Lean proofs, exact Rust geometry and saved design records for *Designing Self-Locking Orthogonal Panel Frames with the Fewest Keys* by Henry H. Shen and Yi'ou Yu, submitted to *Computer-Aided Design*. The Main Theorem states that the minimum number of keys is the number of biconnected blocks of the contact graph. Bridges count as blocks; a single panel needs no key.

The Rust construction reproduces all eight saved outputs and the paper table. The independent verifier checks all sixteen saved designs. Solid finishing reproduces seven designs from saved joint assignments. Catalogue search and Pinwheel exterior-port generation are not ported.

## Quick start

Run from the repository directory:

```sh
cargo build --release --locked -j 12
./target/release/self-locking-frames construct data/frames/closedbox.json > construction.json
./target/release/self-locking-frames verify-design construction.json
./target/release/self-locking-frames verify-design data/designs/solid/closedbox.json
./target/release/self-locking-frames table
./target/release/self-locking-frames verify
```

`verify` writes [docs/VERIFY.md](docs/VERIFY.md). It returns 1 while the solid generator is incomplete and the public record hashes differ from the original byte hashes. The report separates these results from exact agreement with the public reference records. Public records use reader-facing identifiers and portable provenance paths; all rational coordinates and motion paths are preserved.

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
| `solid <frame>` | Finish the saved joint assignment for one of seven bundled frames. Pinwheel returns an explicit error. |
| `blocks <frame>` | Compute the contact graph, its biconnected blocks and the optimal key budget. |
| `table` | Print the eight construction rows as CSV. |
| `verify` | Compare generated records, hashes, reports, graphs and the paper table with `reference/`; write `docs/VERIFY.md`. |

Input commands accept `-` for JSON on standard input. `solid`, `table` and `verify` accept `--root PATH`; the default is the current directory. Outputs go to standard output except the verification document. `--help` lists the syntax.

`verify-design --retain-input` also requires retention for a native rational-box record. `--model-only` selects the mathematical model without this extra requirement. The report always states the selected mode. The saved simultaneous profiles preserve supports and contacts while relocating material, so their standard checks use the mathematical model. Their retention check fails when explicitly requested.

## Data layout

| Location | Contents |
|---|---|
| `lean/` | Formal project and build instructions. |
| `src/`, `tests/` | Rust construction, verifier, graph routines, solid finishing and tests. |
| `data/frames/` | Eight exact input frames and their source provenance. |
| `data/designs/construction/` | Eight simultaneous construction records. |
| `data/designs/solid/` | Eight final solid-panel records. |
| `reference/` | Public versions of the Python outputs, recomputed Python reports, original and public hashes, paper counts and saved solid joint assignments. |
| `docs/` | Record format, solid-generation scope and computed comparison results. |

Build products are ignored. Saved reference records are inputs to comparisons; the simultaneous constructor does not load them. It carries optional provenance from the input frame into its output.

## Data sources

The records and frames accompany the submitted manuscript. `reference/manifest.json` records each original line's SHA-256 and each public record's canonical SHA-256. Canonical JSON sorts object keys, uses compact separators and excludes the terminal newline. Array order is preserved.

The public naming changes affect metadata, key labels and references to those labels, schema names, routing report field names, source path labels and the arithmetic label. The embedded construction reports retain the original set of checks. The separate Python reference reports state the retention mode explicitly. Provenance source hashes identify the original implementations, while their path labels use the public terminology.

## Methods and numerical conventions

All coordinates and geometric decisions use arbitrary-precision rational numbers. Integer JSON numbers and rational or decimal strings are accepted. Binary floating-point JSON coordinates are rejected. `h` is half the common thickness; retention strips have width `epsilon = 2*h`. SHA-256 binds record bytes and is separate from the geometry checks.

The verifier derives contacts from the complete box unions. It checks full-thickness fibres, connected profile interiors, disjoint interiors, positive-area edge contacts, strict nonedge separation, real-joint freedoms, wedge hosts, local locking, unique key rays, key shape, closed key fronts, optimality and all finite and infinite path segments. Retention uses a rational arrangement that includes edges and vertices, so uncovered boundary material fails even when its area is zero.

Contact enumeration uses pairwise rectangle comparisons. Tarjan's edge-stack traversal is linear in the graph's vertices and edges. Label indexing and canonical output sorting are separate. The geometric construction uses deterministic block orders, separated leads, pole moves and nested combs. See [docs/FORMAT.md](docs/FORMAT.md) and [docs/SOLID.md](docs/SOLID.md).

## Tests and citation

```sh
cargo test --locked -j 12 -- --test-threads 12
```

Tests compare every saved verifier report, all construction records and hashes, seven solid finishing records and the paper table. Small tampered records exercise every verifier rule, including closed-boundary retention and arbitrarily distant collisions.

Citation metadata are in [CITATION.cff](CITATION.cff). The code and bundled records use the [MIT license](LICENSE). Dependency terms are in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
