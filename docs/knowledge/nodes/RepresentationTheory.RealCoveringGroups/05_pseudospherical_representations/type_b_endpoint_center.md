---
id: unitary_shimura.type_b_endpoint_center
title: Covering Cartan center in type B simple-endpoint coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.projected_cartan_sign_generation
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.transported_root_rotations
- unitary_shimura.type_b_long_path_parity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBEndpointCenter
  declarations:
  - Langlands.RealCoveringGroups.normalizedRootGenerator_fixed_iff_typeB_cartan_row
  - Langlands.RealCoveringGroups.mem_center_coveringCartan_iff_typeB_long_rows
  - Langlands.RealCoveringGroups.natCard_projected_coveringCartan_center_typeB
  - Langlands.RealCoveringGroups.eq_one_or_eq_typeB_short_projection_of_mem_global_center
  - Langlands.RealCoveringGroups.typeB_projected_short_ne_one
  - Langlands.RealCoveringGroups.exists_typeB_projected_short_index
  - Langlands.RealCoveringGroups.prescribedRootElements_eq_of_unique_involutive_simple
verification:
  alignment: pending
---

# Covering Cartan center in type B simple-endpoint coordinates

**Proposition.** Let $`p:E\to G`$ be a connected double cover with a
normalized root family for an abelian split Cartan subgroup. Assume the
solvable radical of $`\mathrm{Lie}(G)`$ is central. Put $`D=p^{-1}(M)`$
for the compact Cartan $`M`$. Suppose the lifted simple endpoints generate $`D`$, their projections
give a basis of $`M`$ over $`\mathbb F_2`$, and their signs on the normalized
compact root generators are the entries of the type $`B_r`$ Cartan matrix
modulo two. Suppose the last endpoint is involutive and the others have
nontrivial square. Then $`p(Z(D))`$ has order four for even $`r`$ and order
two for odd $`r`$. The projection of the short simple endpoint has order
two, and generates a subgroup of index two or one, respectively. If
$`Z(G)\subseteq M`$, every element of $`Z(G)`$ belongs to this subgroup.

**Proof.** The sign on a normalized simple compact root generator is a
character of $`M`$. Its values on the projected simple endpoints identify
its exponent with the corresponding Cartan row modulo two. A lifted
element commutes with a given endpoint precisely when the endpoint is
involutive or the element fixes its normalized compact root generator.
Thus the center of $`D`$ projects to the common kernel of the long rows.
The short simple endpoint projects to the last basis vector and therefore
has order two. Its index in the projected center follows from the order of
the long-row kernel. A global central element fixes all the generators,
so its coordinate vector satisfies every Cartan row and is supported on
the short coordinate. $`\square`$

**Lemma.** For a normalized split root family of a Lie algebra with
nondegenerate Killing form, suppose that the normalized rank-one maps
are integrated in the linear base group and that the lifted quarter
rotations have their usual reflection action. If the base has just one
involutive simple endpoint and that endpoint is globally central, every
involutive endpoint equals it.

**Proof.** Use induction on roots under simple reflections. The assertion
holds on the base. A simple reflection preserves the endpoint square, and
it carries an involutive endpoint to its conjugate by the normalized
quarter rotation. Conjugation fixes the chosen globally central endpoint.
$`\square`$
