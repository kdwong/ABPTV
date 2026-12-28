---
id: unitary_shimura.symplectic_algebraic_isogeny
title: The algebraic isogeny to the standard symplectic group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- unitary_shimura.algebraic_adjoint_graph
- unitary_shimura.symplectic_matrix_killing
- unitary_shimura.symplectic_center
- unitary_shimura.algebraic_isogeny_center
- classical_and_exceptional_groups.symplectic_scheme_connected
- classical_and_exceptional_groups.symplectic_scheme_points
- classical_and_exceptional_groups.symplectic_scheme_real_points
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticExclusion
  declarations:
  - Langlands.RealCoveringGroups.exists_symplectic_etale_centralIsogeny_of_hasCartanType
  - Langlands.RealCoveringGroups.natCard_center_symplecticGroupScheme_complexPoints
  - Langlands.RealCoveringGroups.nonempty_symplecticMulHomeomorph_of_hasCartanType_of_card_complexCenter_le
verification:
  alignment: pending
---

# The algebraic isogeny to the standard symplectic group

**Proposition.** Let $`G`$ be a smooth geometrically connected
algebraically simply connected affine algebraic group over $`\mathbb R`$
whose real tangent Lie algebra is simple. If a splitting Cartan
subalgebra of this Lie algebra has type $`C_r`$, then there is an étale
central isogeny $`G\to\mathrm{Sp}_{2r}`$ to the standard affine
symplectic group scheme over $`\mathbb R`$. For $`r\ge1`$, the center of the
complex point group of the standard scheme has order two.

**Proof.** The type $`C_r`$ Lie algebra comparison identifies the tangent
Lie algebra of $`G(\mathbb R)`$ with $`\mathfrak{sp}_{2r}(\mathbb R)`$.
The real point comparison for the standard symplectic scheme gives
the same tangent Lie algebra by differentiating the isomorphism with
the real matrix group. The symplectic matrix Lie algebra has zero
center. The standard symplectic scheme is smooth and geometrically
connected. The algebraic graph comparison gives the stated étale
central isogeny.

The complex points of the standard symplectic scheme identify with
the complex symplectic matrix group. Its center consists of the
identity and its negative, which are distinct in positive rank.
$`\square`$

**Corollary.** In the situation of the proposition, suppose that $`r\ge1`$
and that $`Z(G(\mathbb C))`$ is finite of order at most two. Then
$`G(\mathbb R)`$ is isomorphic as a topological group to
$`\mathrm{Sp}(2r,\mathbb R)`$.

**Proof.** The center comparison for étale isogenies implies that the
isogeny in the proposition is an isomorphism. It therefore induces an
isomorphism of topological groups on real points. $`\square`$
