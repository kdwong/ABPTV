---
id: unitary_shimura.original_symplectic_exclusion
title: The named symplectic comparison for the original group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.original_cartan_center_bound
- unitary_shimura.pseudospherical_weyl_invariance
- unitary_shimura.geometric_center_cartan_bound
- unitary_shimura.symplectic_algebraic_isogeny
- root_data.cartan_determinant_index
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticExclusion
  declarations:
  - Langlands.RealCoveringGroups.nonempty_original_symplecticMulHomeomorph_of_cartan_type
  - Langlands.RealCoveringGroups.nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
verification:
  alignment: pending
---

# The named symplectic comparison for the original group

**Proposition.** Let $`G`$ and its covering group satisfy the original
Section 5 hypotheses. Suppose the splitting Cartan subalgebras negated
by the original involution have type $`C_r`$, with $`r>0`$. Then $`G(\mathbb R)`$ is
isomorphic as a topological group to $`\mathrm{Sp}(2r,\mathbb R)`$.

**Proof.** The split torus compatible with the given Borel and
involution supplies the splitting Cartan, the algebraic root
characters with their adjoint weight vectors, and the algebraic
coroot cocharacters. The standard type $`C_r`$ Cartan matrix has
determinant two, so the determinant bound gives
$`|Z(G(\mathbb C))|\le2`$. The étale isogeny to the standard symplectic
group is therefore an isomorphism. Passing to real points gives the
assertion. $`\square`$
