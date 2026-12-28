---
id: unitary_shimura.smooth_locally_finite_subrepresentations
title: Smooth local finiteness and admissibility of subquotients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.finite_smooth_subrepresentation
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFiniteSubrepresentations
  declarations:
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_of_injective_intertwiner
  - Langlands.RealCoveringGroups.IsSmoothLocallyFinite.of_injective
  - Langlands.RealCoveringGroups.IsSmoothLocallyFinite.of_surjective
  - Langlands.RealCoveringGroups.IsAdmissible.of_injective
  - Langlands.RealCoveringGroups.IsAdmissible.of_surjective
  - Langlands.RealCoveringGroups.finrank_invariants_eq_one_of_subquotient
verification:
  alignment: pending
---

# Smooth local finiteness and admissibility of subquotients

**Lemma.** Let $`K`$ be a Lie group and let $`j:U\to W`$ be an
injective equivariant linear map between finite-dimensional complex
$`K`$-representations. If the action on $`W`$ is smooth, then the
action on $`U`$ is smooth.

**Proof.** Choose a linear left inverse $`L:W\to U`$ of $`j`$.
For each $`u\in U`$, the orbit map $`k\mapsto ku`$ equals
$`k\mapsto L(kj(u))`$, which is smooth. $`\square`$

**Theorem.** Let $`K`$ be a Lie group and let $`j:V\to W`$ be an
injective equivariant linear map. If $`W`$ is
[[node:unitary_shimura.finite_smooth_subrepresentation|smooth locally finite]],
then $`V`$ is smooth locally finite.

**Proof.** For $`v\in V`$, choose a finite-dimensional smooth
invariant subspace $`T`$ of $`W`$ containing $`j(v)`$. Then
$`j^{-1}(T)`$ is invariant and contains $`v`$. The restriction of
$`j`$ embeds $`j^{-1}(T)`$ in $`T`$, so $`j^{-1}(T)`$ is finite
dimensional and its action is smooth by the lemma. $`\square`$

**Theorem.** Let $`q:V\to W`$ be a surjective equivariant linear map
of complex representations of a Lie group $`K`$. If $`V`$ is smooth
locally finite, then $`W`$ is smooth locally finite.

**Proof.** For $`w\in W`$, choose a lift $`v`$ and a
finite-dimensional smooth invariant subspace $`S`$ containing $`v`$.
Then $`q(S)`$ is finite dimensional, invariant, and contains $`w`$.
Choose a linear section $`r:q(S)\to S`$. For every $`x\in q(S)`$,
the orbit map on $`q(S)`$ is $`k\mapsto q(kr(x))`$, which is smooth.
$`\square`$

**Theorem.** An equivariant subspace of an admissible representation
is admissible. If $`K`$ is compact, an equivariant quotient of a
smooth locally finite admissible representation is admissible.

**Proof.** Let $`\tau`$ be a smooth irreducible finite-dimensional
representation of $`K`$. Postcomposition with an equivariant
injection induces an injection on the spaces of intertwiners from
$`\tau`$. Postcomposition with a quotient map of a smooth locally
finite representation induces a surjection on these spaces by the
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|intertwiner lifting theorem]].
Both operations therefore preserve finite dimensionality of the
multiplicity space in the asserted direction. $`\square`$

**Corollary.** Let $`K`$ be a compact Lie group and $`V`$ a smooth locally
finite complex representation of $`K`$ with $`\dim V^K=1`$. If a
$`K`$-invariant subspace $`S\subseteq V`$ admits an equivariant quotient
$`Q`$ with $`Q^K\ne 0`$, then $`\dim Q^K=1`$.

**Proof.** A fixed vector in $`Q`$ determines an intertwiner from the
trivial representation on $`\mathbb C`$. By the intertwiner lifting
theorem, it is the image of a fixed vector in $`S`$. Thus $`Q^K`$ is a
quotient of $`S^K`$, which is a subspace of the line $`V^K`$. The
nonzero hypothesis gives the claimed dimension. $`\square`$
