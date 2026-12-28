---
id: unitary_shimura.compact_induction_multiplicity_one
title: Multiplicity one in the compact realization
kind: lemma
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInductionMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_coind_subrepresentation
  - Langlands.RealCoveringGroups.nonempty_equiv_restriction_of_coind_occurrence
verification:
  alignment: pending
---

# Multiplicity one in the compact realization

**Lemma.** Let $`M\leq K`$, and let $`\mu`$ be a finite-dimensional complex
representation of $`K`$ on $`V`$ whose restriction to $`M`$ is irreducible.
Let $`W`$ be a $`K`$-invariant subspace of

$$
\lbrace f:K\to V\mid f(mk)=\mu(m)f(k)\text{ for all }m\in M,\space k\in K\rbrace
$$

with the right translation action. Suppose that $`W`$ contains every function
$`k\mapsto\mu(k)v`$, where $`v\in V`$. Then
$`\dim_{\mathbb C}\mathrm{Hom}_K(V,W)=1`$.

**Proof.** Evaluation at the identity gives an injective linear map

$$
\mathrm{Hom}_K(V,W)\longrightarrow\mathrm{End}_M(V),\qquad
F\longmapsto (v\longmapsto F(v)(1)).
$$

Indeed, equivariance gives $`F(v)(k)=F(\mu(k)v)(1)`$, and the transformation
law at $`m\in M`$ proves that evaluation intertwines the $`M`$-actions.
By hypothesis, $`v\mapsto(k\mapsto\mu(k)v)`$ defines a $`K`$-intertwining map
whose evaluation is the identity. Schur's lemma gives
$`\mathrm{End}_M(V)=\mathbb C\thinspace\mathrm{id}_V`$, so evaluation is
an isomorphism. $`\square`$

**Lemma.** Let $`M\leq K`$, let $`\mu`$ be a complex representation of $`K`$
whose restriction to $`M`$ is irreducible, and let $`\delta`$ be an irreducible
complex representation of $`M`$ on $`U`$. If $`\mu`$ admits a nonzero intertwiner
into a $`K`$-subrepresentation of the functions $`f:K\to U`$ satisfying
$`f(mk)=\delta(m)f(k)`$, with the right translation action, then
$`\mu|_M\simeq\delta`$.

**Proof.** Let $`F`$ be a nonzero intertwiner as above. Equivariance gives
$`F(v)(k)=F(\mu(k)v)(1)`$ for every $`v`$ and $`k`$. Thus evaluation at $`1`$
gives a nonzero linear map $`v\mapsto F(v)(1)`$. For $`m\in M`$, the defining
covariance gives $`F(\mu(m)v)(1)=F(v)(m)=\delta(m)F(v)(1)`$, so this map
intertwines the irreducible $`M`$-actions. It is an isomorphism by Schur's
lemma. $`\square`$
