---
id: unitary_shimura.symplectic_real_tangent_matrices
title: Real tangent vectors and symplectic infinitesimal matrices
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- unitary_shimura.real_points_lie_structure
- classical_and_exceptional_groups.symplectic_scheme_smooth
- classical_and_exceptional_groups.symplectic_scheme_tangent_matrices
---

# Real tangent vectors and symplectic infinitesimal matrices

**Proposition.** The tangent vectors at the identity of the real Lie
group of points of $`\mathrm{Sp}_{2r,\mathbb R}`$ correspond
bijectively to $`\mathfrak{sp}_{2r}(\mathbb R)`$. The matrix corresponding
to a tangent vector is the infinitesimal coefficient of its point over
the dual numbers. Let $`A`$ be a commutative $`\mathbb R`$-algebra and let
$`c\in A`$. Under the homomorphism of dual numbers that extends scalars
to $`A`$ and sends $`\varepsilon`$ to $`c\varepsilon`$, the infinitesimal
coefficient becomes the entrywise scalar extension multiplied by $`c`$.

**Proof.** For the smooth affine symplectic group, the ordinary
tangent vectors at the identity correspond bijectively to points
over the real dual numbers specializing to the identity. The
infinitesimal matrix comparison takes each such point to the
coefficient of $`\varepsilon`$. Naturality of the matrix point map
applies the given homomorphism of dual numbers to each entry.
$`\square`$

The earlier Lean edition contains the proof in [`SymplecticRealTangentMatrices.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SymplecticRealTangentMatrices.lean).
