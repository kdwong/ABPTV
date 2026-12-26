# Lemmas 12.1, 12.4, 12.7, and 12.9: exhaustion and detection

The displayed compact families, including all middle-degree choices,
together with the trivial representation exhaust the spherical petite
compact types. The assertions concern irreducible petite $`K`$-types
with nonzero $`M`$-fixed vectors, as in Definition 10.7.

The new proofs identify the compact representations themselves.
The argument for the odd orthogonal product includes rank one.
Positivity on the spherical line is proved to imply nonnegativity
on the trivial isotypic subspace, so the trivial type can be omitted
from the testing family.

The complete detection deductions use Theorem 13.23 as an explicit
accepted hypothesis. No separate displayed-family detection assertion,
form-identification hypothesis, or Weyl-support comparison is admitted.
Theorems 13.10 and (13.12) are not needed in this direct deduction.
The parameter domain is inherited from Theorem 13.23.

All twelve current source files passed focused Lean checks. Their
exact source digests and successful records are retained in
`lean/tmp/petite-exhaustion-20261120/published-verification.json`.
The combined proof check has 32 transitive-axiom reports, all containing
only `propext`, `Classical.choice`, and `Quot.sound`. This includes the
trivial-type assertions and the central compact descent used with the
previously proved original-group comparisons. The complete report is
`lean/tmp/petite-exhaustion-20261120/CompleteProofAxioms-03.log`.

The changes to the Grassmann occurrence source only name three local
instances, allowing the combined proofs to be checked in one Lean
environment. No mathematical statement in that source is changed.

The four numbered entries are recorded as **Proved in Lean (with
admitted result)**, with Theorem 13.23 linked as the direct admitted input.
Whole-project Lean verification of the current sources remains outstanding.
