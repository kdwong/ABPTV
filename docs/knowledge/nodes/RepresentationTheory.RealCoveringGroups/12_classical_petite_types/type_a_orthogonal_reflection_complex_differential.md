---
id: unitary_shimura.type_a_orthogonal_reflection_complex_differential
title: Complexification of the orthogonal reflection identity
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_orthogonal_conjugation_differential
- unitary_shimura.type_a_orthogonal_block_exponential
---

# Complexification of the orthogonal reflection identity

**Proposition.** Let $`V`$ be a finite-dimensional complex representation
of $`\mathrm O(n)`$ with smooth restriction to $`\mathrm{SO}(n)`$.
Let $`g`$ be the reflection in a coordinate hyperplane and let $`R`$ be
its diagonal matrix. If complexified special orthogonal tangents
$`X`$ and $`Y`$ have matrix velocities related by $`Y=RXR`$, then
$`d\rho_{\mathbb C}(Y)\rho(g)=\rho(g)d\rho_{\mathbb C}(X)`$.
The matrix velocities are taken in the complexification of the standard
matrix realization, which on real Cayley tangents is multiplication by two.

**Proof.** The matrices of the real and imaginary parts of $`Y`$ are
obtained by conjugating the corresponding matrices for $`X`$ by $`R`$.
Indeed, both factors of $`R`$ have real entries. Apply the real
differential conjugation identity to both parts, and combine the
identities by complex linearity. $`\square`$

The earlier Lean edition contains the proof in [`TypeAOrthogonalReflectionDifferential.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOrthogonalReflectionDifferential.lean#L40).
