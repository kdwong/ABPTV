---
id: unitary_shimura.type_a_grassmann_reflection_evaluation
title: Identity evaluation under coordinate reflection
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_positive_determinant
- unitary_shimura.type_a_orthogonal_grassmann_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalReflectionDifferential
  declarations:
  - Langlands.RealCoveringGroups.typeAOrthogonalGrassmann_evaluation_reflection
verification:
  alignment: pending
---

# Identity evaluation under coordinate reflection

**Proposition.** Let $B$ be the orthogonal stabilizer of a
coordinate subspace and its orthogonal complement. Let $f$
be an orthogonal equivariant map into the functions on $B\backslash
\mathrm O(n)$. For every coordinate reflection $g$ and every
vector $v$ in the domain of $f$, one has $f(\rho(g)v)(1)=f(v)(1)$.

**Proof.** The matrix of $g$ is diagonal and preserves both coordinate
subspaces. Thus $g$ belongs to $B$. Equivariance gives
$f(\rho(g)v)(1)=f(v)(g)$, and $B$-invariance gives $f(v)(g)=f(v)(1)$.
$\square$
