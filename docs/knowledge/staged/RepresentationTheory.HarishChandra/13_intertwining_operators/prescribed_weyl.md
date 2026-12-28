---
id: unitary_shimura.prescribed_weyl
title: Coherent Weyl products for a given long operator
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.prescribe_transport
- harish_chandra.wall_factor
- unitary_shimura.weyl_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PrescribedWeyl
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.prescribed_weyl
---

# Coherent Weyl products for a given long operator

**Theorem.** Consider an arrangement of parabolics with the same
Levi, indexed by the relative chambers, an irreducible admissible
inducing module, and a family of compact realizations, finitely
generated at the given parameter. Suppose a standard rational system
is given and the full space of maps from the initial chamber $`s`$
to the last chamber $`t`$ is spanned by its long operator. Assume the
two inductions in stages at each adjacent pair are given by the
wall geometry, with the wall coordinate equal to one on the direction
of specialization.

In any equivalent realizations $`X_i`$, prescribe a nonzero map
$`T:X_s\to X_t`$, taking the identity in the compact realization if
$`s=t`$. Then there exists a simultaneous standard rational system
whose transported values $`B_{ij}`$ satisfy $`B_{st}=T`$, the identity
law and $`B_{ik}=B_{jk}B_{ij}`$ for $`i\leq j\leq k`$. Increasing
values are nonzero. Every adjacent increasing value is induced from
a nonzero regular value on the corresponding opposite pair in the
wall Levi. Every length-additive Weyl factorization with admissible
partial products gives the identical product of the corresponding
operators.

**Proof.** Prescribe the normalization at the terminal chamber by
transporting $`T`$ to the compact realization. In each wall apply the
induction-in-stages theorem to the new regular line generator.
The nonzero inner operator is unique for the two outer evaluations.
The inclusion theorem for separating walls along a length-additive
Weyl product now permits successive application of the composition
law. $`\square`$
