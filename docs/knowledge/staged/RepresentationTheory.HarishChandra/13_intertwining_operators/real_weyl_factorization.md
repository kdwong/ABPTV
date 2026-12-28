---
id: unitary_shimura.real_weyl_factorization
title: Factorization of the long operator for the prescribed opposite parabolics
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.real_standard_system
- harish_chandra.compact_levi_stabilizer
- harish_chandra.standard_endpoints
- harish_chandra.harish_chandra_equiv
- unitary_shimura.weyl_endpoints
- harish_chandra.wall_factor
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RealWeylFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.real_weyl_factorization
---

# Factorization of the long operator for the prescribed opposite parabolics

**Theorem.** Under the hypotheses of the real standard system
theorem, with the following change, let $`I`$ and $`I^-`$ denote the normalized algebraic inductions
from the two given parabolics with the same Levi module and character.
The initial Cartan presentation requires only representatives on split
coordinates for the simple reflections. Its grading is independent
of the choice of a positive real inducing weight.
For the compact Levi assume only that the image of its real group
in the ambient compact group equals the stabilizer of the grading
in the compact real form. This replaces the density, inclusion
and full algebraic stabilizer assumptions.
Then $`\mathrm{Hom}_{\mathfrak g,K}(I,I^-)`$ is a line.
For every nonzero $`T`$ in this line, the kernel of $`T`$ is the unique
largest proper submodule of $`I`$, and its image is the irreducible
socle of $`I^-`$. There exists one coherent normalization of the
rational intertwining operators whose product along every admissible
length-additive expression for the long Weyl element equals $`T`$.
If there are no relative walls, this last assertion requires $`T`$
to be the canonical identification. Each adjacent factor is induced
from the corresponding operator in the larger Levi.

**Proof.** The compact orbit of the grading is real. The theorem on
the real compact Levi supplies Zariski density of the Levi subgroup
and identifies its algebraic stabilizer. The real standard system theorem supplies the wall
pairs and parabolic splittings. Use the compact evaluation equivalences of the original
parabolics. The preceding theorem and transport of a one-dimensional
space of homomorphisms give the assertions on the kernel, image
and dimension. Prescribe the transported value of $`T`$ at the two
extreme chambers. The adjacent factors of the resulting system
are regular and nonzero, so the theorem on induction at a wall
applies to them. The inversion-set criterion turns a length-additive
expression with admissible partial products into a chain of nested
sets of relative walls. Composition on this chain and the two
evaluation equivalences give the asserted identity. $`\square`$
