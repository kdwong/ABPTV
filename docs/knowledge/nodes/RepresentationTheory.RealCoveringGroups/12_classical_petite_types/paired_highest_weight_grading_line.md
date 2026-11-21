---
id: unitary_shimura.paired_highest_weight_grading_line
title: The grading eigenspace of a paired highest-weight vector
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.graded_highest_weight_maximality
- unitary_shimura.orthogonal_isotropic_root_spaces
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicHighestWeights
  declarations:
  - Langlands.RealCoveringGroups.orthogonalPairing_grading_maximality_and_line
verification:
  alignment: pending
---

# The grading eigenspace of a paired highest-weight vector

**Proposition.** Let $V$ be an irreducible module for the
paired orthogonal Lie algebra. Fix an injective real height
function that negates paired labels and use its paired diagonal
$H$ as grading element. If $v\ne0$ is a common eigenvector
of the paired diagonal and is killed by every positive paired
root matrix, write $z$ for its eigenvalue under $H$. Then every
eigenvalue of $H$ on $V$ has real part at most $\operatorname{Re}(z)$,
and the $z$-eigenspace is the line $\mathbb C v$.

**Proof.** A paired Borel element is the sum of a paired diagonal
and an element in the sum of the positive adjoint eigenspaces.
The latter element kills $v$ since each positive eigenspace
is spanned by paired root matrices. Thus the Borel preserves
$\mathbb C v$. The negative subalgebra complements the Borel
and lies in the sum of the negative adjoint eigenspaces.
Apply the maximality and line assertions for negative generation.
$\square$
