---
id: unitary_shimura.type_a_grassmann_reflection_evaluation
title: Identity evaluation under coordinate reflection
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.type_a_orthogonal_grassmann_restriction
---

# Identity evaluation under coordinate reflection

**Proposition.** Let $`B`$ be the orthogonal stabilizer of a
coordinate subspace and its orthogonal complement. Let $`f`$
be an orthogonal equivariant map into the functions on $`B\backslash \mathrm O(n)`$. For every coordinate reflection $`g`$ and every
vector $`v`$ in the domain of $`f`$, one has $`f(\rho(g)v)(1)=f(v)(1)`$.

**Proof.** The matrix of $`g`$ is diagonal and preserves both coordinate
subspaces. Thus $`g`$ belongs to $`B`$. Equivariance gives
$`f(\rho(g)v)(1)=f(v)(g)`$, and $`B`$-invariance gives $`f(v)(g)=f(v)(1)`$.
$`\square`$

The earlier Lean edition contains the proof in [`TypeAOrthogonalReflectionDifferential.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOrthogonalReflectionDifferential.lean#L104).
