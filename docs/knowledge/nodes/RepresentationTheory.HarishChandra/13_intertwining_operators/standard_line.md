---
id: unitary_shimura.standard_line
title: Factorization for standard parabolic inductions on a line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.rational_cocycle
- unitary_shimura.adjacent_stages
- unitary_shimura.line_normalization
- harish_chandra.grading_line
- unitary_shimura.parabolic_blocks
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardLine
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.standard_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Factorization for standard parabolic inductions on a line

Take a finite central arrangement with initial and opposite
chambers. Give every chamber a compact family of inductions
from the same irreducible admissible module on a common grading
line. Assume a compatible
opposite for each chamber, the usual strict chamber inequalities,
and the induction in stages with Bruhat weight filtrations
at every increasing adjacent pair. Suppose the ordinary
eigenforms at the final chamber are nonzero. Then there are
simultaneous nonzero representatives of the regular
specializations for all increasing intervals. They span the
regular specialization lines, are the identity for empty
intervals, multiply exactly for increasing triples, and factor
along every finite increasing string.

Moreover the increasing operators are the regular values of
one rational cocycle on all ordered pairs.

**Proof.** Finite multiplicities follow by evaluation. The
generic simplicity theorem applies separately in every chamber
in the single chosen direction. Induction in stages constructs
a regular specialization with injective pullback across each
wall. Apply the normalization theorem on a line.
Use the rational normalization theorem with the initial chamber. Induction on
the number of intervals gives the string identity. $`\square`$
