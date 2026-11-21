---
id: unitary_shimura.type_a_even_paired_highest_weight_uniqueness
title: Agreement of canonical paired highest weights
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.paired_highest_weight_grading_line
- unitary_shimura.orthogonal_paired_compact_equivalence
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannOrthogonalTypes
  declarations:
  - Langlands.RealCoveringGroups.typeAEvenPairedHighestWeights_agree
verification:
  alignment: pending
---

# Agreement of canonical paired highest weights

**Proposition.** Let $W$ be an irreducible smooth finite-dimensional
complex representation of $\mathrm{SO}(2r)$, with $r\geq1$. Choose
two identifications of the complexified compact Lie algebra with the
paired orthogonal matrices that both send the chosen imaginary plane
generators to the same paired diagonal generators. If $v$ and $w$ are
nonzero highest-weight vectors for the two identifications with integral
weights $m$ and $n$, then $m=n$ and $w\in\mathbb C v$.

**Proof.** The grading diagonal is a linear combination of the paired
diagonal generators with real coefficients. Thus it gives the same
operator for the two identifications and both of its eigenvalues on
the chosen vectors are real. The maximality criterion shows that
these eigenvalues are equal. Its eigenspace is the line spanned by
$v$, so $w$ is a nonzero multiple of $v$. Since each of the paired
diagonal generators acts by the same operator in both realizations,
their eigenvalues agree on that line. Therefore $m=n$. $\square$
