---
id: unitary_shimura.real_reductive_factorization
title: Weyl factorizations with the original parabolics and an arbitrary split central character
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.real_standard_system
- harish_chandra.compact_levi_stabilizer
- harish_chandra.lift_parabolic_family
- harish_chandra.central_parabolic_system
- unitary_shimura.central_unitary_restriction
- harish_chandra.graded_comparison
- harish_chandra.harish_chandra_equiv
- harish_chandra.standard_endpoints
- harish_chandra.match_normalization
- harish_chandra.wall_factor
- unitary_shimura.weyl_endpoints
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RealReductiveFactorization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.real_reductive_factorization
---

# Weyl factorizations with the original parabolics and an arbitrary split central character

**Theorem.** Assume the real Cartan hypotheses of the real
standard system theorem after removal of a split central summand.
The initial Cartan presentation includes simple reflection representatives
on the split subspace. The half traces and the Levi pairs at the
simple walls are constructed from these hypotheses.
For the compact Levi use the equality of its real image
with the real compact stabilizer of the grading in place of
the density, inclusion and algebraic stabilizer hypotheses.
Let $`r,s`$ be compatible projections of the ambient and Levi pairs
with sections $`j,n`$ preserving the compact embeddings and with $`n`$
preserving the real Levi. Assume $`re_1=es`$, $`e_1n=je`$ and equality
of the compact inclusions. Fix opposite parabolics in the larger
pair whose degree projects to the given grading. Take an irreducible
unitarizable Harish-Chandra module $`E`$ for the larger Levi, with
tempered exponents after restriction by $`n`$. Let $`\nu_1`$ be an
invariant Lie character vanishing on the compact algebra whose
restriction by $`n`$ has real part in the open positive face.
Any initial grading in the corresponding face may be used.

All chamber parabolics and projections exist. The normalized
inductions $`I,O`$ from the two given parabolics and the intermediate
inductions are Harish-Chandra modules. The space of homomorphisms
from $`I`$ to $`O`$ is a line. Every nonzero $`T`$ in this space has
greatest proper kernel $`\mathrm{rad}I`$ and least nonzero
image $`\mathrm{soc}O`$, which is irreducible. One rational
system realizes $`T`$ along all admissible length-additive Weyl
factorizations, provided in the case of coinciding end chambers that
$`T`$ is the canonical identification. The compact operators at every
increasing pair coincide with those of one rational system for
the restricted Levi module. At each adjacent pair the latter
operator is induced from the corresponding relative rank-one Levi.

**Proof.** Restriction along the real section is irreducible and
unitarizable. The omitted central action is scalar. The compact orbit of
the grading is real. The compact stabilizer theorem therefore
gives all three compact Levi assertions. Form the
standard system for the restriction. Lift its parabolic splittings
by the theorem on central extensions of a family and apply the
central comparison of normalized inductions. In particular
the varying character is

$$
\eta_z(Y)=\nu_1(Y)+\mu_z(sY)-\nu_1(nsY),
$$

where $`\mu`$ is the family for the restriction. Both end gradings
agree with those of the specified parabolics. Comparison of the
graded graphs gives their compact evaluation equivalences.

Apply the theorem on end modules to transfer the line of
homomorphisms and the extremal submodules. Prescribe $`T`$ at the two
ends. Matching normalizations gives a standard system for the
restriction with the same values on increasing pairs. The
induction theorem at a wall applies to these values, which are
regular and nonzero. Apply the Weyl product theorem to the larger
pair and the two evaluation isomorphisms. $`\square`$
