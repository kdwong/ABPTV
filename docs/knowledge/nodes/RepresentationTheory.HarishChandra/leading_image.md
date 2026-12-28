---
id: harish_chandra.leading_image
title: The image theorem for an algebraic leading form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.leading_form
- harish_chandra.long_operator
- harish_chandra.long_multiplicity
- harish_chandra.pair_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.LeadingImage
  declarations:
  - Langlands.HarishChandra.Parabolic.leading_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The image theorem for an algebraic leading form

**Theorem.** Let $`V`$ be an algebraic pair module, $`E`$ an irreducible Levi module and $`\bar P`$ a parabolic with Levi projection split by a Lie homomorphism. Let $`e:V^\vee\to E^*`$ be a linear map whose translates separate points. Suppose that a nonzero bilinear form $`L`$ on $`V\times V^\vee`$ depends only on the matrix coefficient on words in the joint action and is represented by a unique nonzero $`\bar P`$-morphism $`\beta:V\to E`$ as in [[node:harish_chandra.leading_form|the leading form theorem]].

Then there exists a unique simultaneous morphism $`T:V\to I_{\bar P}(E,\nu)`$ satisfying $`(e f)((Tv)(1))=L(v,f)`$. Its kernel is the greatest proper submodule, its image is simple, and every morphism from a proper submodule to this image is zero. Every irreducible quotient of $`V`$ is uniquely isomorphic over $`V`$ to $`T(V)`$.

**Proof.** Frobenius reciprocity lifts $`\beta`$. If the coefficient vanishes identically then $`L(v,f)=L(0,f)=0`$. The [[node:harish_chandra.long_operator|image theorem]] therefore applies to $`T`$. Equality of leading values on equal coefficients gives [[node:harish_chandra.long_multiplicity|multiplicity one]] and the assertion about quotients follows by simplicity. $`\square`$
