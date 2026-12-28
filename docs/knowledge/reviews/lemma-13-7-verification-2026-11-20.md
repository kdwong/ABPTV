# Lemma 13.7: proof and verification

The complete mathematical draft was written before formal verification in
`lean/tmp/lemma137/proof.md`. The proof establishes the equality of the
ordered Weyl operators for every representation and every fixed word of
reflections, hence for every fixed reduced expression of every Weyl element.

## Mathematical scope

The definitions retain the parameter transformed by all preceding
reflections, and multiplication is in the order of ABPTV (13.3).
`WeylWordRegular` specifies the ordinary domain by requiring every
denominator to be nonzero. The comparison proves equality of these domains.

The retained-system specialization uses the prescribed map $`2I`$.
The dual-system specialization uses the prescribed map $`2\Gamma`$ and its
proved reflection identity. The existing root-length theorem identifies
the multipliers with $`2`$ on long roots and $`1`$ on short roots outside type
$`G_2`$. The type-$`G_2`$ case uses the retained system, as in Definition 6.1.
No equality of operators or additional Weyl-equivariance assertion is assumed
in either specialized theorem.

The complex-parameter statements explicitly use the transpose of the complex
scalar extension of the Cartan map. The rational statements extend every
given complex Weyl representation to the fraction field of complex
polynomials and use the universal Cartan parameter. The nonvanishing of all
universal denominators is proved: their constant terms are $`1`$.
Finite-dimensionality and unitarity are unnecessary for this identity.

## Formal verification

The following current source files were checked successively with Lean 4.33.0,
using the project's Lake environment and a separate directory for the results:

1. `WeylOperators.lean`;
2. `AssociatedRootDatum.lean`;
3. `RootPairingLengthComparison.lean`;
4. `RootPairingMetaplecticParity.lean`;
5. `AssociatedWeylOperators.lean`.

All five checks passed. The two new source files produced no warnings.
The unchanged parity prerequisite produced only its existing instance and
style warnings. The checks are reproducible using
`lake env pwsh -NoProfile -File tmp/lemma137/check.ps1 -Module <module>`.

The independent file `lean/tmp/lemma137/Axioms.lean` checked the transitive
axioms of 21 definitions and theorems, including all comparison statements,
both ordinary-domain equivalences, and universal-denominator nonvanishing.
Every declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`. Its complete output is `lean/tmp/lemma137/Axioms.log`.
Neither new source contains `sorry`, `admit`, a custom axiom, or an unsafe
declaration.

The new modules are included through the existing
`RealCoveringGroups.lean` import in the default project root. A complete
project build was not run; this report certifies the focused theorem and
prerequisite checks described above.

## Review of definitions and placement

The normalized factor is the displayed formula (13.2); the word product is
the displayed ordered product (13.3). Ordinary evaluation and the
rational-function identity are distinguished throughout. Existing root
pairings, Weyl groups, reflection elements, linear maps, tensor products,
and scalar-extension homomorphisms are reused. Both new modules belong to
the existing real covering groups topic, and their principal declarations
carry the corresponding mathematical references. Every new line has at
most 100 characters.

The design check reported 50 findings in other, unchanged files and none
in either new source or any other file touched for Lemma 13.7. The full
list is retained in `lean/tmp/lemma137/design-lint.log`.

The operator comparison is the full formal assertion of Lemma 13.7.
Statements identifying these formal Weyl operators with actual
principal-series intertwiners remain the separate assertions of
Proposition 13.18 and Corollary 13.19.

## Mathematical references

The mathematical catalogue check passed with zero errors and 34 warnings
concerning other entries. The declaration-reference check found 5,025 matched
references and zero cross-mismatches. These checks used the fixed source copy
`../tmp/lemma137-review-20261120T013458Z`; the five Lean source files verified
above have exactly their recorded SHA-256 hashes in that copy. Other proof
work continued in the shared working tree. The complete reference-check
output is retained in `lean/tmp/lemma137/blueprint-fixed.log`.

The local mathematical pages were regenerated at
`../tmp/lemma137-blueprint`, and their generated references were validated.
The source-copy record and verification outcome are retained in that
directory's `publication.json`. The offline `progress.html` records
Lemma 13.7 as proved. These records concern local verification; no remote
publication or whole-project Lean verification is asserted.
