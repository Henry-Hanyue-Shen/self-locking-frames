# Solid design generation

`solid <frame>` implements exact finishing of the saved joint assignments for Closed box, Open box, Shelf unit, Cabinet, Stepped wall, Bowtie and Staircase. It reads the starting solids and take-apart trees from `reference/solid_inputs.jsonl`, checks that the requested input rectangles match, and computes the final geometry. Its seven outputs equal the corresponding public final records.

The finishing operations fill each forward key fibre to a common front plane, extend it past obstacles in its transverse projection, and give nonhost panels a clearance of epsilon/160. Bowtie and Stepped wall regain required input material; Stepped wall also trims conflicting stock extensions. Exact grid unions coalesce the final profiles and choose a common integer scale. The independent verifier checks the result, and every complete translation ray is recomputed.

The catalogue assignment search, stock-extension search and take-apart search are not ported. The command uses their saved results and reports that fact on standard error. A changed frame is rejected instead of reusing an unrelated assignment. Pinwheel returns an error because its exterior-port generation is not ported. Its final saved record remains available to `verify-design` with retention enabled.

## Catalogue parameters

The source finishing script uses the large-key catalogue's K=20 helpers for grid profiles, coalescing and extrusion. These helpers use the supplied thickness during finishing. They do not reset it to the constructor's default.

The saved assignments use more than one thickness parameter. With G the smallest gap in the extended stock frame, the construction parameter is K = G/epsilon. It is 3 for Closed box, Open box, Shelf unit, Cabinet, Stepped wall and Staircase, 4 for Bowtie and 12 for the starting Pinwheel. The supplied source hashes for those saved constructors differ from the corresponding supplied engine files, so their original source-byte identities are not established by those files.

The final Pinwheel uses cyclic-overhang exterior ports and a separate exterior tusk key. Its generating script invokes a later exterior-port constructor and bypasses that constructor's conservative thickness gate while retaining the complete independent geometry checks. This implementation is not included here. The retained final geometry passes all rules and the input-material check at delta/12.

## Saved data

The starting records retain only the fields used for finishing, original part order, original source line and original source hash. Their original geometry is unchanged. Final records preserve the geometry, keys, trees, profile descriptions, counts and check values of the supplied outputs; the source-file label uses public terminology.

`verify` separately reports sixteen accepted saved designs, seven equal regenerated solid designs, and the unported generation stages. It returns a nonzero exit status for the open comparisons.
