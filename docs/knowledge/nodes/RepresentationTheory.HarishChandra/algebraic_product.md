---
id: harish_chandra.algebraic_product
title: The Langlands quotient for products detected on ordinary eigenforms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_comparison
- harish_chandra.evaluation_eigenform
- harish_chandra.eigenform_image
- harish_chandra.eigenform_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicProduct
  declarations:
  - Langlands.HarishChandra.Parabolic.algebraic_product
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Langlands quotient for products detected on ordinary eigenforms

**Theorem.** Let $`A,B`$ be opposite split parabolic pairs for the grading $`a`$, let $`E`$ be irreducible admissible with $`d(a)=\omega`$, and suppose $`\nu`$ is invariant and vanishes on the compact Levi algebra. Put $`V=I_A(E,\nu)`$ and $`W=I_B(E,\nu)`$. Assume the ordinary exponent and restricted pairing hypotheses of [[node:harish_chandra.jacquet_comparison|the comparison theorem]] on $`V`$ and $`W^\vee`$. Let $`\mathfrak u`$ map into the parabolic algebra for $`B`$, and suppose the $`\mathfrak u`$-coinvariants of the inducing module twisted for $`B`$ are nonzero. Put

$$
 \chi=\nu(-a)+\rho_B(-a)-\omega.
$$

For any realizations $`V'\simeq V`$, $`W'\simeq W`$, let $`U:V'\to W'`$ induce an injection by pullback on the ordinary eigenforms for $`\mathfrak u,-a,\chi`$. Then the transported map $`V\to W`$ is nonzero, has greatest proper kernel and simple image, and spans the full morphism space, with unique scalar coefficients.

**Proof.** The scalar action of $`-a`$ on $`E`$ is $`-\omega`$. Apply [[node:harish_chandra.evaluation_eigenform|evaluation on the opposite induction]] to obtain a nonzero ordinary eigenform. The comparison theorem supplies a generator of the full morphism space with greatest proper kernel. Injectivity is preserved by [[node:harish_chandra.eigenform_transport|transport]], so [[node:harish_chandra.eigenform_image|detection of the simple image]] applies. $`\square`$
