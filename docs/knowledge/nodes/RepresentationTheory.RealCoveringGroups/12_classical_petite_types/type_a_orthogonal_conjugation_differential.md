---
id: unitary_shimura.type_a_orthogonal_conjugation_differential
title: Conjugation of the special orthogonal differential by orthogonal elements
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_block_exponential
- unitary_shimura.special_orthogonal_cayley_chart
---

# Conjugation of the special orthogonal differential by orthogonal elements

**Proposition.** Let $`V`$ be a finite-dimensional complex representation
of $`\mathrm O(n)`$ with smooth restriction to $`\mathrm{SO}(n)`$.
Write $`d\rho`$ for the differential of that restriction. Let
$`X,Y\in\mathfrak{so}(n,\mathbb R)`$ and $`g\in\mathrm O(n)`$ satisfy
$`Y=gXg^{-1}`$. Then $`d\rho(Y)\rho(g)=\rho(g)d\rho(X)`$.

**Proof.** For every real $`t`$, conjugation of the matrix exponential
gives $`\exp(tY)=g\exp(tX)g^{-1}`$. For $`v\in V`$, the representation
identity gives

$$
\rho(\exp(tY))\rho(g)v=\rho(g)\rho(\exp(tX))v.
$$

Both sides are smooth paths in $`V`$ by the assumption on the
restriction. Differentiation at $`t=0`$ gives the claimed equality
for every $`v`$. The Cayley tangent coordinates multiply both real
skew tangents by two to give their matrix velocities, so the same
conjugation relation holds in those coordinates. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOrthogonalBlockExponential.lean#L104) contains the formal proof of this independent result.
