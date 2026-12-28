---
id: harish_chandra.iwasawa_grading
title: Infinitesimal Iwasawa decomposition with integral grading
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_iwasawa
- harish_chandra.nonzero_coinvariants
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaGrading
  declarations:
  - Langlands.HarishChandra.Osborne.IsIwasawa
  - Langlands.HarishChandra.Osborne.IsIwasawa.good
  - Langlands.HarishChandra.Osborne.IsIwasawa.nonzero
  - Langlands.HarishChandra.Osborne.IsIwasawa.weights
  - Langlands.HarishChandra.Osborne.IsIwasawa.action_span
  - Langlands.HarishChandra.Osborne.IsIwasawa.powers
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal Iwasawa decomposition with integral grading

**Definition.** Fix the data of the infinitesimal Iwasawa
decomposition in [[node:harish_chandra.osborne_iwasawa|Osborne's lemma]].
In addition fix $`H\in\mathfrak g`$ and a finite set $`B`$
spanning $`i(\mathfrak u)`$, with the following property.
For each $`X\in B`$ there are $`Y\in\mathfrak g`$ and an integer
$`d>0`$ such that $`X+Y\in\mathfrak k`$, $`[H,X]=dX`$ and
$`[H,Y]=-dY`$.

**Lemma.** Every Harish-Chandra module has a good filtration
for $`i`$ and, when nonzero, has nonzero first coinvariants.
In any representation the elements of $`B`$ give a finite
set of grading weights at least one, and their actions span
the image of $`\mathfrak u`$, so all powers can be calculated
on this finite set.

**Proof.** Apply Osborne's lemma and the nonvanishing theorem.
The bracket equations are preserved by Lie homomorphisms and
the span identity by the linear map of the representation.
The equality of powers follows by induction. $`\square`$
