---
id: harish_chandra.closed_image
title: Zariski closure and restriction of regular functions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.closure_group
- harish_chandra.convolution_points
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ClosedImage
  declarations:
  - Langlands.HarishChandra.closed_image
---

# Zariski closure and restriction of regular functions

**Theorem.** Let $`G`$ be a complex affine group and $`r:L\to G`$
a group homomorphism. There is an affine group $`H`$ with a closed
embedding $`j:H\to G`$ and a homomorphism $`s:L\to H`$ with dense
image such that $`js=r`$. The kernel of $`j^*`$ consists precisely
of the functions vanishing on $`r(L)`$.

**Proof.** Apply the preceding construction to the image of $`r`$
under the convolution identification. The dual of the quotient
map is the inclusion $`j`$. Every point $`r(x)`$ factors through
the quotient, uniquely by surjectivity. These factorizations are
multiplicative by uniqueness. A regular function on the quotient
vanishing on their image lifts to a function vanishing on $`r(L)`$,
whose class in the quotient is zero. $`\square`$
