---
id: unitary_shimura.induced_weyl_product
title: Products on the normalized algebraic inductions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_products
- harish_chandra.is_compact_family
- harish_chandra.standard_transport
- harish_chandra.transport_long
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.InducedWeylProduct
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.induced_weyl_product
---

# Products on the normalized algebraic inductions

**Proposition.** Fix normalized inductions over the relative
chambers and a simultaneous rational normalization in the compact
realization. Suppose that the map between the extreme chambers
spans the long intertwining space, has greatest proper kernel
and least nonzero image. At the specified character, evaluation
at the identity identifies each compact realization with the
corresponding normalized induction. Under these identifications
the operators on the inductions are the identity on the diagonal,
are nonzero on increasing intervals and compose on nested intervals.

In particular for every length-additive expression starting at
the identity whose partial products carry the simple Levi system
to a simple system in the fixed base, the operator of the product
is the ordered composition of the factor operators. The long
operator is nonzero, has radical as kernel and irreducible socle
as image, and induces the unique isomorphism of any given simple
quotient onto that image over the inducing standard module.

**Proof.** The existence and uniqueness of the identifications
follow from the compact realization theorem. Transfer all
operators by those isomorphisms. The isomorphisms cancel at
intermediate vertices. Additivity of the lengths gives nested
sets of separating walls by the Weyl product theorem. The empty
set is contained in the set of all walls, so the long operator
is nonzero. Transport of the simple head and socle gives the
remaining assertions. $`\square`$
