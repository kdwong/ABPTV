---
id: unitary_shimura.compact_cartan_orthogonal
title: The orthogonal complement of the split directions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.coroot_restriction
- unitary_shimura.split_coroot_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactCartanOrthogonal
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.compact_cartan_orthogonal
---

# The orthogonal complement of the split directions

**Lemma.** Suppose a Cartan subalgebra is the sum of a compact
part $`U`$ and the complexification of the real directions $`Z(y)`$
of a split Cartan. Suppose the Killing form makes $`U`$ orthogonal
to every simple restricted coroot and satisfies

$$
 2\kappa(Z(\alpha_i^\vee),Z(y))=d_i y(\alpha_i),\qquad d_i>0
$$

for each restricted simple root. Then every Cartan element
annihilating $`Z(X^*)`$ under $`\kappa`$ lies in $`U`$.

**Proof.** Write the given element as $`W+Z(x)+\mathrm i Z(y)`$
with $`W\in U`$. Pair it with each $`Z(\alpha_i^\vee)`$ and use
the displayed formula. We obtain
$`d_i(x(\alpha_i)+\mathrm i y(\alpha_i))=0`$ for every $`i`$.
Since $`d_i>0`$, both real and imaginary parts vanish. The simple
roots form a basis, so $`x=y=0`$. $`\square`$
