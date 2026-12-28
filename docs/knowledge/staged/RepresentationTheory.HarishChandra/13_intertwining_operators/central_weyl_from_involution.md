---
id: unitary_shimura.central_weyl_from_involution
title: Prescribed products and arbitrary split central characters
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.reductive_weyl_factorization
- unitary_shimura.restricted_iwasawa_of_involution
- harish_chandra.prescribe_transport
- harish_chandra.match_normalization
- harish_chandra.central_parabolic_system
- harish_chandra.wall_factor
- unitary_shimura.weyl_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CentralWeylFromInvolution
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.central_weyl_from_involution
---

# Prescribed products and arbitrary split central characters

**Theorem.** In the real Cartan and relative wall hypotheses of
the prescribed product theorem, adjoin a split central summand to
the ambient Lie algebra and its Levi by compatible central splittings
and projections on the parabolics. Require the section on the Levi
to respect the real forms. Use any irreducible unitarizable
Harish-Chandra module of the enlarged Levi satisfying the ordinary
tempered exponent criterion in the original split root directions.
Use any invariant inducing character of the enlarged Levi, trivial
on the compact Lie algebra and with the prescribed real part in the
original directions.

The normalized inductions for the enlarged pair are Harish-Chandra
modules. The space of long operators is one-dimensional. Each nonzero
long operator has the greatest proper kernel and the irreducible
opposite socle as image. Subject to the identity normalization for
the empty product, each such map occurs as the long value of a
simultaneous rational system. Its increasing values are nonzero and
satisfy all admissible length-additive Weyl product identities.
In the common compact realization its increasing operators are
exactly those of a standard system before adjoining the centre.
In particular, the adjacent maps are the same linear maps as those
induced from the individual wall Levis before the central extension.

**Proof.** Restrict the irreducible inducing module along the real
section. The split central ideal acts by a scalar character.
The two minimal gradings give the restricted coordinates, with
unchanged compact image. Apply the tempered system theorem to the
restriction and then the theorem on central extension. This
preserves the compact space and every operator on it. Transport
to normalized inductions and prescribe the long value using the
one-dimensionality theorem. Match this normalization on the original
system by the same scalar ratios. The theorem on a single wall
applies to its normalized generators. The length-additive product
identities follow from the product law and inclusion of the
inversion sets. $`\square`$
