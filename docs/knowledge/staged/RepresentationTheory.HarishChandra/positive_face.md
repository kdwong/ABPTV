---
id: harish_chandra.positive_face
title: The positive summand at a common wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_centralizers
- harish_chandra.restrict_to_face
- harish_chandra.positive_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveFace
  declarations:
  - Langlands.HarishChandra.Parabolic.HasRelativeWeights.positive_face
---

# The positive summand at a common wall

**Proposition.** Let $`D=j\circ J`$ be as in the theorem on
restriction to a wall centralizer. Assume that
$`\gamma_r(z)=0`$, that $`\gamma_i(x)\gamma_i(z)>0`$ for $`i\ne r`$,
and that $`\gamma_r(x)\gamma_r(u)>0`$. Then

$$
\mathfrak n_{\mathfrak g}(D(x))=
\mathfrak n_{\mathfrak g}(D(z))+
j\big(\mathfrak n_{\mathfrak l}(J(u))\big).
$$

**Proof.** Positivity at $`z`$ implies positivity at $`x`$. In
$`\mathfrak l`$ the only possible nonzero weights are multiples
of $`\gamma_r`$, so $`J(x)`$ and $`J(u)`$ have the same positive
summand. Its image is positive for $`D(x)`$. Conversely consider
a simultaneous weight vector positive at $`x`$. Its weight
$`c\gamma_i`$ stays positive at $`z`$ for $`i\ne r`$. When $`i=r`$
the vector belongs to the image of $`j`$ and its preimage is
positive at $`J(x)`$, hence also at $`J(u)`$. The assertion follows
by the spanning theorem for the positive summand. $`\square`$
