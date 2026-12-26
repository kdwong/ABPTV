---
id: unitary_shimura.linear_petite_double_edge
title: Exclusion of the sign character at a double edge
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.linear_petite_rank_two
- unitary_shimura.compact_rotation_generation
- unitary_shimura.periodic_compact_spectrum
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteDoubleEdge
  declarations:
  - Langlands.RealCoveringGroups.eq_zero_of_compactDoubleEdge_squared_eigenvalues
  - Langlands.RealCoveringGroups.eq_zero_of_compactDoubleEdge_quarterRotations_neg
verification:
  alignment: pending
---

# Exclusion of the sign character at a double edge

**Proposition.** Let $`A,B,C`$ be endomorphisms of a complex vector space
such that $`[B,C]=[B+C,A]=0`$ and $`[B,[B,A]]=A`$. Suppose neither $`B`$ nor $`C`$
has eigenvalue $`3`$ or $`-3`$, and $`B-C`$ has neither eigenvalue $`4`$ nor
$`-4`$. If $`A^2v=B^2v=C^2v=4v`$, then $`v=0`$.

**Proof.** The commuting projections onto the $`2`$ and $`-2`$ eigenspaces
of $`B`$ and $`C`$ decompose $`v`$ into four simultaneous eigenvectors.
The two with opposite eigenvalues vanish by the hypothesis on $`B-C`$.
The relations imply $`[C,A]=-[B,A]`$ and $`[C,[B,A]]=-A`$. Hence
$`A+[B,A]`$ shifts the two eigenvalues by $`(1,-1)`$, and $`A-[B,A]`$
shifts them by $`(-1,1)`$. For either joint eigenvalue $`(2,2)`$ or
$`(-2,-2)`$ each shift would produce an eigenvalue $`3`$ or $`-3`$ of
one of the two operators. Thus both maps vanish on the remaining
components of $`v`$. Their sum is $`2A`$, so $`Av=0`$ and $`A^2v=4v`$
implies $`v=0`$. $`\square`$

**Corollary.** Let $`\alpha,\beta,\gamma`$ be smooth compact
one-parameter subgroups with respective tangents $`X,Y,Z`$.
Suppose $`\alpha`$ and $`\beta`$ have period $`2\pi`$, conjugation
by $`\alpha(\pi/2)`$ takes $`\beta`$ to $`\gamma`$, and the curve
$`t\mapsto\beta(t)\gamma(-t)`$ is conjugate to $`\alpha`$.
Suppose also that $`[Y,Z]=[Y+Z,X]=0`$ and $`[Y,[Y,X]]=-X`$.
Then in a smooth finite-dimensional compact representation of level
at most two along $`\alpha,\beta`$, their quarter rotations have
no common negative eigenvector.

**Proof.** The imaginary differentials of the three curves satisfy
the commutator relations of the proposition. The conjugacies
transfer the level bound to the imaginary differential of $`\gamma`$
and to the difference of the two long differentials. A common
negative eigenvector for the first two quarter rotations is also
negative for the third by conjugation. The periodic quarter-rotation
calculation gives squared imaginary eigenvalue four for all three.
Apply the proposition. $`\square`$
