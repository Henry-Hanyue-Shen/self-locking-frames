# Formal proof

The project uses Lean 4.30.0 and Mathlib v4.30.0, with exact dependency revisions in `lake-manifest.json`. Its library consists of the 508 modules in `Conj1/`.

## Build

Use the toolchain in `lean-toolchain`. From this directory, obtain the dependencies and their Mathlib build cache when network access is available:

```sh
lake exe cache get
python3 -B build.py --jobs 6
```

`build.py` uses Python's standard library and Unix file locks. It runs `lake --no-cache build Conj1` with at most the requested number of Lean processes, each using one worker thread. The allowed job count is 1 through 12. Its toolchain links, locks and generated wrapper stay under `.lake/`. With local dependencies and their compiled libraries already present, only the second command is needed.

The lakefile declares only the existing library and selects its directory modules explicitly. There is no required root `Conj1.lean` module.

## Main statements

`Conj1.Main.conjecture1` proves the existence of a design with one key per graph block and the lower bound for every design of a finite nonempty connected orthogonal endpoint frame.

`Conj1.Main.kappa_eq_numBlocks` states that the infimum of the key counts equals the number of blocks, as a value in `WithTop Nat`. The formal value for an infimum over no designs is infinity. Bridges count as blocks, and a singleton has zero blocks.

Both declarations are in `Conj1/Main.lean`. `Conj1.GlueGeom.exists_design_with_numBlocks_keys` in `Conj1/GlueGeomExistence.lean` also gives the geometric existence statement across type universes.

## Axioms

After building, print the theorem dependencies with:

```sh
lake env lean -j1 Conj1/Main.lean
```

The file contains `#print axioms` commands for both main statements. Their dependencies are `propext`, `Classical.choice` and `Quot.sound`. These are Lean's proposition extensionality, classical choice and quotient soundness principles.

## Proof and executable checks

The formal theorem concerns the mathematical model. The executable Rust verifier independently checks each finite rational design record; the Lean project does not prove equivalence of the Rust implementation and the formal definitions.
