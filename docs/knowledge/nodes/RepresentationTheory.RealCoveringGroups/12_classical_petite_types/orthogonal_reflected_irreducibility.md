---
id: unitary_shimura.orthogonal_reflected_irreducibility
title: Irreducibility from two exchanged summands
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReflectedIrreducibility
  declarations:
  - Langlands.RealCoveringGroups.isIrreducible_of_inequivalent_exchanged_summands
verification:
  alignment: pending
---

# Irreducibility from two exchanged summands

**Proposition.** Let $V$ be a finite-dimensional representation of $G$ over $\mathbb C$, and let $\phi:H\to G$ be a homomorphism. Suppose that the representation of $H$ obtained through $\phi$ is the direct sum of two inequivalent irreducible subrepresentations $S$ and $T$. If some element of $G$ exchanges $S$ and $T$, then $V$ is irreducible as a representation of $G$.

**Proof.** Let $P$ be a nonzero $G$-invariant subspace. Since $P$ is finite-dimensional, its restriction to $H$ has an irreducible subrepresentation $U$. Projection to $S$ and to $T$ gives two $H$-equivariant maps on $U$. At least one is nonzero. Every nonzero projection is an isomorphism by irreducibility, so the inequivalence of $S$ and $T$ implies that exactly one is nonzero. Therefore $U$ is one of $S,T$, and $P$ contains that summand. Applying the element that exchanges the summands shows that $P$ contains both, hence that $P=V$. $\square$
