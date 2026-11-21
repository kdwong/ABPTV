---
id: unitary_shimura.multiplicity_free_embedding
title: Embedding a multiplicity-free semisimple module
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding
  declarations:
  - Langlands.RealCoveringGroups.exists_injective_linearMap_of_multiplicityFree
  - Langlands.RealCoveringGroups.exists_injective_intertwiningMap_of_multiplicityFree
verification:
  alignment: pending
---

# Embedding a multiplicity-free semisimple module

**Proposition.** Let $R$ be a ring and let $M$ and $N$ be left $R$-modules. Suppose that $M$ is semisimple and that no two distinct simple submodules of $M$ are isomorphic. If each simple submodule of $M$ admits an injective $R$-linear map to $N$, then so does $M$.

**Proof.** Choose a decomposition $M=\bigoplus_{i\in I}M_i$ into simple submodules and inclusions $a_i:M_i\to N$. These inclusions define a sum map $a:M\to N$. If its kernel is nonzero, semisimplicity gives a simple submodule $P\subseteq\ker a$. For any $0\ne x\in P$, some coordinate projection of $x$ is nonzero. Each nonzero projection from $P$ to a summand is an isomorphism. Since the $M_i$ are pairwise nonisomorphic, exactly one projection on $P$ is nonzero. Thus $P$ lies in the corresponding summand, on which $a$ is injective. This contradicts $P\subseteq\ker a$. $\square$

**Corollary.** Let $V$ be a semisimple representation of a group over a field and suppose that no two distinct irreducible subrepresentations of $V$ are equivalent. If every irreducible subrepresentation of $V$ embeds in a second representation $W$, then $V$ embeds in $W$.

**Proof.** Apply the proposition to the modules over the group algebra. The group-algebra submodules are exactly the invariant subspaces, and the group-algebra homomorphisms are the equivariant linear maps. $\square$
