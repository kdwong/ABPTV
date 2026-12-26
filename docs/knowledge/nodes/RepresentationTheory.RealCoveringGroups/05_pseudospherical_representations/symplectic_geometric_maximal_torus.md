---
id: unitary_shimura.symplectic_geometric_maximal_torus
title: Geometric maximality of the real symplectic diagonal torus
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- reductive_groups.split_maximal_torus_definition
- classical_and_exceptional_groups.symplectic_diagonal_torus
- classical_and_exceptional_groups.symplectic_scheme_points
- unitary_shimura.algebraic_imaginary_centralizer
---

# Geometric maximality of the real symplectic diagonal torus

**Proposition.** For every integer $`r\geq 0`$, the diagonal split torus
$`T`$ of $`\mathrm{Sp}_{2r,\mathbb R}`$ is geometrically maximal.

**Proof.** Choose $`s\in T(\mathbb R)`$ with diagonal entries $`i+2`$ and
$`(i+2)^{-1}`$ on the two coordinates of the $`i`$-th symplectic pair, for
$`0\leq i<r`$. Write $`v_p`$ for the entry at position $`p`$. The $`v_p`$ are
pairwise distinct. Let $`A`$ be a commutative $`\mathbb R`$-algebra and
$`g`$ a symplectic matrix over $`A`$ commuting with the image of $`s`$.
For every pair $`p\ne q`$, the commutation relation implies
$`(v_q-v_p)g_{pq}=0`$ in $`A`$. Since $`v_q-v_p`$ maps to a unit of $`A`$,
the entry $`g_{pq}`$ is zero. The diagonal symplectic matrices are the
image of $`T(A)`$.

The algebraic centralizer of $`s`$ is closed in the affine group
$`\mathrm{Sp}_{2r,\mathbb R}`$, so it is affine. Apply the point
calculation with $`A`$ its coordinate algebra and $`g`$ its inclusion
into the symplectic group. The resulting factorization through $`T`$
is a homomorphism because the torus inclusion is a monomorphism.
Conversely, $`T`$ centralizes $`s`$ by commutativity. Thus $`T`$ is the
algebraic centralizer of $`s`$.

Scalar extension preserves the equalizer defining the centralizer.
Every torus over $`\mathbb C`$ containing $`T_{\mathbb C}`$ centralizes
the image of $`s`$ and hence lies in $`T_{\mathbb C}`$. This proves
maximality. $`\square`$

The earlier Lean edition contains the proof in [`SymplecticGeometricMaximalTorus.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SymplecticGeometricMaximalTorus.lean#L186).
