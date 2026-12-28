---
id: unitary_shimura.geometric_center_cartan_bound
title: The center on complex points and the Cartan determinant
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.geometric_center_split_cartan
- unitary_shimura.geometric_center_root_characters
- unitary_shimura.complex_torus_character_kernel
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanCenterBound
  declarations:
  - Langlands.RealCoveringGroups.finite_and_card_complexCenter_le_of_cartanDet
verification:
  alignment: pending
---

# The center on complex points and the Cartan determinant

**Proposition.** Let $`G`$ be a smooth geometrically connected affine
real algebraic group whose real Lie algebra has nondegenerate Killing
form. Let $`T`$ be a closed split torus whose tangent image is a splitting
Cartan subalgebra $`\mathfrak a`$. Suppose each root of $`\mathfrak a`$
is the differential of an algebraic adjoint weight of $`T`$ with a
nonzero weight vector, and each coroot is the tangent generator of an
algebraic cocharacter of $`T`$. If a Cartan matrix $`A`$ of $`\mathfrak a`$
satisfies $`1\le|\det A|\le2`$, then $`Z(G(\mathbb C))`$ is finite of order
at most $`|\det A|`$.

**Proof.** The kernels of the finitely many roots are proper
hyperplanes in $`\mathfrak a`$, so a regular element exists. The
centralizer of its exponential identifies each central complex point
with a point of $`T(\mathbb C)`$. The adjoint weight equations imply
that every simple-root character is one on these points. The simple
coroots form a basis of $`\mathfrak a`$. Evaluating the differentials of
the simple roots on this basis gives the transpose of $`A`$. The bound
on the common kernel of the simple-root characters therefore applies.
$`\square`$
