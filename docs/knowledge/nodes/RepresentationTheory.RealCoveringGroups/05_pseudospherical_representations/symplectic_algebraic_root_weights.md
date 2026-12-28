---
id: unitary_shimura.symplectic_algebraic_root_weights
title: Monomial weights on the symplectic tangent matrices
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.RootData
uses:
- classical_and_exceptional_groups.symplectic_diagonal_torus_adjoint
- unitary_shimura.symplectic_compact_cartan
---

# Monomial weights on the symplectic tangent matrices

**Proposition.** Let $`T`$ be the diagonal split torus of
$`\mathrm{Sp}_{2r,\mathbb R}`$, with signed defining weights
$`w_p=\pm e_i`$. For $`\chi\in\mathbb Z^r\setminus\lbrace0\rbrace`$ the following
are equivalent.

1. There exists a nonzero $`X\in\mathfrak{sp}_{2r}(\mathbb R)`$ such that,
   for every commutative $`\mathbb R`$-algebra $`A`$ and every $`t\in T(A)`$,
   conjugation by $`t`$ on the extension of $`X`$ to $`A`$ scales it by
   the evaluation of $`\chi`$ at $`t`$.
2. The exponent $`\chi`$ is $`w_p-w_q`$ for some distinct positions $`p,q`$.

**Proof.** For the forward implication, choose a nonzero entry $`X_{pq}`$.
Use the universal torus point over $`\mathbb R[\mathbb Z^r]`$, which
corresponds to the identity homomorphism on that algebra. The entry
formula gives $`[w_p-w_q]X_{pq}=[\chi]X_{pq}`$. The scalar $`X_{pq}`$ is a
unit, so the two monomials are equal. Their exponents are equal by
linear independence of the monomial basis. Since $`\chi\ne0`$, the
positions are distinct.

For the converse, take the standard symplectic root matrix at
$`(p,q)`$. It is nonzero since its $`(p,q)`$ entry is one. All its
nonzero entries have signed weight difference $`w_p-w_q`$, by the
diagonal Lie bracket formula applied to each coordinate of the
weight lattice. The entry formula therefore gives the required
equation over every $`A`$. $`\square`$

The earlier Lean edition contains the proof in [`SymplecticAlgebraicRootWeights.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SymplecticAlgebraicRootWeights.lean#L57).
