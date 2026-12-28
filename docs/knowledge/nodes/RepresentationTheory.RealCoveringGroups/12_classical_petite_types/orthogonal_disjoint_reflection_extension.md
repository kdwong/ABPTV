---
id: unitary_shimura.orthogonal_disjoint_reflection_extension
title: Uniqueness for two summands exchanged by reflection
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.orthogonal_paired_compact_equivalence
---

# Uniqueness for two summands exchanged by reflection

**Proposition.** Let $`N`$ be a normal subgroup of $`K`$ and suppose
$`K=N\cup rN`$ with $`r^2=1`$. Let $`V`$ and $`W`$ be irreducible
$`K`$-representations. Suppose an $`N`$-representation $`U\ne0`$ embeds
into each of their restrictions. In each representation assume the
embedded copy of $`U`$ has zero intersection with its translate by
$`r`$. Then $`V`$ and $`W`$ are equivalent, with the embeddings of $`U`$
corresponding.

**Proof.** If $`f`$ denotes either embedding, then
$`(u,w)\mapsto f(u)+\rho(r)f(w)`$ is injective by disjointness.
Normality shows that $`a\in N`$ acts on the two factors as
$`\tau(a)`$ and $`\tau(r^{-1}ar)`$, where $`\tau`$ is the given action
on $`U`$. The element $`r`$ exchanges the factors. The image is
therefore invariant under $`K`$, and it is the whole representation
by irreducibility. Both representations have this description on
$`U\oplus U`$, yielding the stated equivalence. $`\square`$

The earlier Lean edition contains the proof in [`OrthogonalDisjointReflectionExtension.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OrthogonalDisjointReflectionExtension.lean#L112).
