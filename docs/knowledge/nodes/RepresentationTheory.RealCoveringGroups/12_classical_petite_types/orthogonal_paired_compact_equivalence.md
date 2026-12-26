---
id: unitary_shimura.orthogonal_paired_compact_equivalence
title: Comparison of compact types with the same paired highest weight
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.orthogonal_isotropic_root_spaces
- unitary_shimura.finite_representation_irreducibility
---

# Comparison of compact types with the same paired highest weight

Let $`K`$ be a connected compact Lie group. Fix a paired orthogonal
matrix Lie algebra, an injective real height function that changes
sign under the opposite map, and one positive coordinate in each
pair. Denote the associated diagonal generators by $`R_i`$. The
positive root generators are the paired matrix units whose row
height exceeds their column height.

**Proposition.** Let $`V`$ and $`W`$ be smooth irreducible
finite-dimensional complex representations of $`K`$. Suppose that two
Lie algebra comparisons from the complexified Lie algebra of $`K`$ to
the paired matrix algebra send the same fixed elements to the
generators $`R_i`$. Suppose that $`v\in V`$ and $`w\in W`$ are nonzero,
that each is annihilated by the positive root generators in its
respective comparison, and that their eigenvalues on the $`R_i`$ agree.
Then there is an equivalence of $`K`$-representations taking $`v`$ to $`w`$.

**Proof.** The composite of the inverse first comparison with the
second fixes every $`R_i`$. Hence it fixes the height diagonal, which is
the sum of the $`R_i`$ weighted by their respective heights. The
composite sends each adjoint eigenspace of the height diagonal into
itself. In particular, the second vector is annihilated by the
positive adjoint eigenspaces when transported to the first comparison.
All paired diagonals are linear combinations of the $`R_i`$, so the
vectors have the same diagonal character. Highest-weight uniqueness
for the paired orthogonal algebra gives a Lie module equivalence
sending $`v`$ to $`w`$. It intertwines the original group actions because
$`K`$ is connected. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OrthogonalPairedCompactEquivalence.lean#L39) contains the formal proof of this independent result.
