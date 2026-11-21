---
id: unitary_shimura.multiplicity_free_quotient
title: Irreducible constituents of a semisimple quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.multiplicity_free_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeQuotient
  declarations:
  - Langlands.RealCoveringGroups.exists_injective_intertwiningMap_quotient_range_iff
  - Langlands.RealCoveringGroups.intertwiningMap_range_le_of_on_irreducibles
verification:
  alignment: pending
---

# Irreducible constituents of a semisimple quotient

**Proposition.** Let $G$ be a group and let $E$ and $F$ be representations over a field. Suppose that $F$ is semisimple, and let $a:E\to F$ be an injective intertwiner. Let $U$ be an irreducible representation. Suppose that every intertwiner $U\to F$ is proportional to any fixed injective intertwiner $U\to F$. Then $U$ occurs in the quotient $F/a(E)$ if and only if it occurs in $F$ and is absent from $E$. Here occurrence means the existence of an injective intertwiner.

**Proof.** Choose an invariant complement to $a(E)$, which provides an equivariant section of the quotient map. If $U$ occurs in the quotient, compose its embedding with the section to obtain an embedding $f:U\to F$. An embedding $b:U\to E$ would make $f$ a scalar multiple of $ab$ by the hypothesis. Its composition with the quotient map would then be zero, which contradicts the given quotient embedding.

Conversely, suppose that $U$ occurs in $F$ and is absent from $E$. Let $f:U\to F$ be an embedding. If its composition with the quotient map were zero, the image of $f$ would lie in $a(E)$. Since $a$ identifies $E$ with $a(E)$, this would give an embedding of $U$ in $E$. Thus the composition is nonzero and is injective by irreducibility. $\square$

**Lemma.** Let $E$ be semisimple, and let $a,b:E\to F$ be intertwiners. If $b(S)\subseteq a(E)$ for every irreducible subrepresentation $S$ of $E$, then $b(E)\subseteq a(E)$.

**Proof.** The kernel of the composition of $b$ with the quotient map $F\to F/a(E)$ contains every irreducible subrepresentation of $E$. Their sum is $E$ by semisimplicity. $\square$
