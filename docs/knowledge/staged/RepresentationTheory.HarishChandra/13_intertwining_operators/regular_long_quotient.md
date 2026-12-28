---
id: unitary_shimura.regular_long_quotient
title: The quotient realized by independently normalized Weyl factors
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.regular_weyl_products
- unitary_shimura.transported_factors
- harish_chandra.transport_long
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.RegularLongQuotient
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.regular_long_quotient
---

# The quotient realized by independently normalized Weyl factors

**Theorem.** Fix a simultaneous standard system on the relative
chambers. Suppose its operator between the extreme chambers has
greatest proper kernel and least nonzero image and spans the entire
space of intertwiners. Let $`w_0=1`$ and $`w_{j+1}=v_j w_j`$ describe
a length-additive admissible factorization ending at the relative
longest element. Write $`Q_j`$ for the corresponding chamber. At
each step choose any nonzero intertwiner regular along the given
direction. Choose an isomorphism $`a_i`$ from each compact
realization to a pair module $`X_i`$. Transport every factor using
the two adjacent isomorphisms.

The product $`B`$ of the transported operators is nonzero. Its kernel
is the radical of $`X_{Q_0}`$ and its image is the irreducible socle
of $`X_{Q_n}`$. The product induces the unique isomorphism between
the head and this socle that realizes $`B`$. It spans the space of
maps between these end terms. Each simple quotient of the source
is uniquely isomorphic over that source to the image of $`B`$.

**Proof.** Length additivity and the inversion set of the relative
longest element give the two extreme chambers. By the regular
factorization theorem the product in the compact realization is
nonzero. All intermediate changes of realization cancel. Hence
the transported product is nonzero as well. Apply the transport
theorem for the long operator to this product. $`\square`$
