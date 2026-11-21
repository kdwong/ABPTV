---
id: unitary_shimura.type_a_even_grassmann_first_occurrence
title: First Grassmannian occurrence in even dimension
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_even_grassmann_restriction_cases
- unitary_shimura.type_a_even_paired_highest_weight_uniqueness
- unitary_shimura.type_a_grassmann_smaller_occurrence
- unitary_shimura.type_a_even_grassmann_extension
- unitary_shimura.type_a_compact_weight_norm
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannFirstOccurrence
  declarations:
  - Langlands.RealCoveringGroups.exists_typeAEvenGrassmannHighestWeight_of_firstOccurrence
verification:
  alignment: pending
---

# First Grassmannian occurrence in even dimension

**Proposition.** Let $K=\mathrm O(2r)$ with $r\geq1$, and consider the canonical real Grassmannians of degrees $0,\ldots,r$ obtained by taking the spans of the first coordinate vectors of the ordered rotation planes. Let $0\leq q\leq r$. Suppose that the finite-dimensional irreducible complex representation $V$ of $K$ occurs in the functions on the Grassmannian of degree $q$ and has smooth special orthogonal restriction. If $q>0$, suppose further that $V$ does not occur in the smooth compact-finite functions on the Grassmannian of degree $q-1$. For each irreducible special orthogonal summand $W$ of $V$, there is a canonical paired highest weight $m=(m_1,\ldots,m_r)$ of $W$, and $m_i$ is nonzero exactly when $i\leq q$. If $c=(2^q,0^{r-q})$ and $\rho_c$ is the half-sum of the positive compact roots, then
$$
\|c+2\rho_c\|^2\leq\|m+2\rho_c\|^2,
$$
with equality if and only if $|m_i|=c_i$ for every $i$.

**Proof.** Let $j:W\to V$ be the inclusion. The restriction comparison gives a canonical paired highest-weight vector $v$ in $W$ of weight $m$. The coordinates of $m$ are even integers, with $m_i=0$ for $i>q$, and $|m_j|\leq m_i$ for $i<j$. The connected smaller-occurrence theorem applies to $W$. Its highest weight equals $m$, since in both constructions the diagonal elements come from the same ordered plane rotations.

Suppose that $q>0$ and $m_i=0$ for some $i\leq q$. The order inequalities imply that $m_j=0$ for every $j\geq i$. In particular the final coordinate of $m$ is zero, so $j$ is bijective and the final-plane reflection fixes $j(v)$. The connected smaller-occurrence theorem gives a smooth compact-finite occurrence of $W$ in degree $q-1$. The canonical highest-weight vector constructed from this occurrence spans the same line as $v$. Consequently identity evaluation on $v$ determines every connected intertwiner into the functions in degree $q-1$. Transporting the occurrence along $j$, the extension from a reflection-fixed vector gives an orthogonal occurrence of $V$ in degree $q-1$. Extension of the quotient functions preserves smoothness and compact finiteness, yielding a contradiction. Thus the support is exactly as asserted. The shifted norm inequality and its equality criterion follow from the compact weight norm comparison for the even root system. $\square$
