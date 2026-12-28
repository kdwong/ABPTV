---
id: harish_chandra.radical_brackets
title: Images of parabolic radicals and descent of a functional
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RadicalBrackets
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.radical_brackets
  - Langlands.HarishChandra.Parabolic.Opposite.descend_form
  - Langlands.HarishChandra.Parabolic.Opposite.derived_vanishing
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Images of parabolic radicals and descent of a functional

**Lemma.** Let $`B,B'`$ be opposite in $`\mathfrak l`$ with common
Levi inclusion $`n:\mathfrak m\to\mathfrak l`$ and grading $`b`$.
The image of the nilradical of $`B`$ lies in
$`[nb,\mathfrak l]`$. Consequently every linear form $`f`$ on
$`\mathfrak l`$ vanishing on $`[nb,\mathfrak l]`$ takes the same
value on an element of $`B`$ as on its Levi projection.
If $`f`$ vanishes also on
$`n\mathfrak m\cap[\mathfrak l,\mathfrak l]`$, it vanishes on
$`[\mathfrak l,\mathfrak l]`$.

**Proof.** Each positive eigenvector $`Y`$ of $`\mathrm{ad}(nb)`$
is the bracket of $`nb`$ with the inverse eigenvalue times $`Y`$.
Such vectors span the radical. Subtracting the image of the
Levi projection proves descent. Apply the same argument to $`B'`$
with grading $`-b`$. Every element in the derived ideal is a sum
of images from $`B,B'`$. Removing their radical terms leaves a Levi
element still in the derived ideal, on which the form vanishes.
$`\square`$
