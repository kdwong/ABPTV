---
id: unitary_shimura.irreducible_permuted_lines
title: Irreducibility for transitively permuted lines
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.IrreduciblePermutedLines
  declarations:
  - Representation.isIrreducible_of_permuted_lines
verification:
  alignment: pending
---

# Irreducibility for transitively permuted lines

**Lemma.** Let $\rho$ be a complex representation of a group $G$ on $V$. Let $(L_j)_{j\in J}$ be a nonempty family of one-dimensional subspaces spanning $V$. Suppose that for all $i,j\in J$ some $g\in G$ carries $L_i$ onto $L_j$. For every pair of distinct indices $i,j$, suppose some $s\in G$ acts by a scalar on each $L_k$, and that its scalars on $L_i$ and $L_j$ differ. Then $V$ is irreducible.

**Proof.** Let $U$ be a nonzero invariant subspace and write a nonzero vector in $U$ as a finite sum of vectors from distinct lines. Fix an index $i$ with nonzero component. For each other index $j$ in the sum, choose a distinguishing element $s$ with scalars $a_i,a_j$ on $L_i,L_j$, respectively. The operator $(\rho(s)-a_j\operatorname{id}_V)/(a_i-a_j)$ preserves $U$, fixes the component in $L_i$, and kills the component in $L_j$. Applying these operators in succession gives a nonzero vector of $L_i$ in $U$. Thus $U$ contains $L_i$, hence all the lines by transitivity, and therefore $U=V$. $\square$
