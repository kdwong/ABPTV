---
id: unitary_shimura.two_row_deletion_self_dual
title: Self-duality of the two-row deletion representation
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.two_row_polytabloids
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSelfDual
  declarations:
  - Langlands.RealCoveringGroups.twoRowDeletionKernelSelfDual
verification:
  alignment: pending
---

# Self-duality of the two-row deletion representation

**Proposition.** Let $`I`$ be a finite set and let $`P_r`$ be the space
of complex functions on its $`r`$-element subsets. For $`r\geq1`$ let
$`D_r:P_r\to P_{r-1}`$ be subset deletion. Then the action of
$`\mathrm{Sym}(I)`$ on $`\ker D_r`$ is equivalent to its
contragredient.

**Proof.** The symmetric bilinear form $`B(f,g)=\sum_S f(S)g(S)`$
on $`P_r`$ is invariant under permutations of the subsets. The
matrix of $`D_r`$ has real coefficients, so the kernel is stable
under complex conjugation. If $`f`$ is in the radical of the
restricted form, then $`B(f,\overline f)=\sum_S |f(S)|^2=0`$.
Hence $`f=0`$. The restricted form gives a linear injection of the
kernel into its dual, which is an isomorphism by finite dimension.
Invariance makes this isomorphism equivariant for the
contragredient action. $`\square`$
