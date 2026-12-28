---
id: harish_chandra.jacquet_image
title: The image theorem from ordinary exponents and Casselman duality
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_form
- harish_chandra.leading_form
- harish_chandra.leading_image
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetImage
  declarations:
  - Langlands.HarishChandra.Parabolic.jacquet_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The image theorem from ordinary exponents and Casselman duality

**Theorem.** Let $`V`$ be a $`(\mathfrak g,K)`$-module, let $`\overline P`$
have Levi subgroup $`M`$ and compact Levi subgroup $`H`$, and let $`E`$ be
an irreducible admissible $`(\mathfrak m,H)`$-module. Fix a grading element
$`A`$ fixed by $`H`$ and central in $`\mathfrak m`$. Suppose the negative
eigenvectors in the nilradical of $`\overline P`$ span that nilradical and
the family $`R`$ of positive generators is preserved by $`H`$ and under
brackets with $`\mathfrak m`$. Let $`e:V^\vee\to E^*`$ satisfy the hypotheses
on $`q`$ of [[node:harish_chandra.jacquet_form|the preceding proposition]],
including the exponent estimate on the first quotient. Assume that
the translates of $`e`$ separate $`V^\vee`$, that $`e`$ intertwines the Levi
actions contragrediently for the specified normalized induction from
$`\overline P`$, and that the restricted Casselman pairing exists.
Then there is a morphism $`T:V\to I_{\overline P}(E,\nu)`$ whose kernel
is the largest proper submodule of $`V`$. Its image is irreducible, is
isomorphic over $`V`$ to every irreducible quotient of $`V`$, and is not
a quotient of any proper submodule.

**Proof.** The hypotheses of the preceding proposition produce a nonzero
leading form. Admissibility represents it in $`E`$ by
[[node:harish_chandra.leading_form|the representation lemma]].
The same lemma gives an opposite parabolic functional. Apply
[[node:harish_chandra.leading_image|the algebraic image theorem]]
to the functional and its leading form. $`\square`$
