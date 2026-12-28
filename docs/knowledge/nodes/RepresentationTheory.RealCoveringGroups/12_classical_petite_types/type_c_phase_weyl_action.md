---
id: unitary_shimura.type_c_phase_weyl_action
title: The compact Weyl action on type C phase weights
kind: lemma
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_spherical_phase_weights
- unitary_shimura.type_c_compact_normalizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseWeylAction
  declarations:
  - Langlands.RealCoveringGroups.typeC_normalizer_intertwines_phase
  - Langlands.RealCoveringGroups.typeC_normalizer_maps_jointPhaseWeight
verification:
  lean: pending
  mathematical: pending
  alignment: pending
---

# The compact Weyl action on type C phase weights

Let $`K`$ be the compact symplectic matrix subgroup, let $`A`$ be the diagonal
symplectic subgroup, and let $`N=N_K(A)`$. Write $`\beta_i(t)`$ for rotation
by $`t`$ in the $`i`$th coordinate plane. For $`g\in N`$, let $`p`$ be the
permutation underlying its signed-permutation image.

**Lemma.** For every coordinate $`i`$ and real number $`t`$,
$`\beta_{p(i)}(t)g=g\beta_i(t)`$. If $`V`$ is a smooth finite-dimensional
complex representation, all coordinate phases are smooth, and $`v`$ has
joint phase weight $`m`$, then $`gv`$ has joint phase weight $`m\circ p^{-1}`$.
Here joint phase weight $`m`$ means that the differential of $`\beta_i`$
acts on the vector by $`-i m_i`$ for every coordinate $`i`$.

**Proof.** In complex coordinates $`g`$ is a monomial matrix with
permutation $`p`$. Multiplication by the diagonal phase matrix on the left
or right gives the displayed identity entry by entry. Differentiate its
action on $`v`$ at $`t=0`$. This gives phase weight $`m_i`$ in coordinate
$`p(i)`$, as asserted. $`\square`$
