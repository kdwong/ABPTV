---
id: unitary_shimura.petite_classical_classification
title: Classification of irreducible petite representations of classical Weyl groups
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.petite_classical_weyl_comparison
  - unitary_shimura.petite_even_signed_permutation_group
  - unitary_shimura.signed_subset_representations
  - unitary_shimura.classical_signed_weyl_groups
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Proposition 9.2, p. 727
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalWeylCartan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCWeylCoordinateClassification
  declarations:
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_typeA
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_typeBC
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_typeBC_with_simple_reflections
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_typeD
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_typeD_with_simple_reflections
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_typeC_in_coordinates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Classification of irreducible petite representations of classical Weyl groups

**Proposition.** Let $`P`$ be a finite reduced crystallographic real root
system with a prescribed base of classical Cartan type. Every irreducible
complex representation of $`W(P)`$ that is petite for this base is one of the
representations in the following list. In type $`A_{n-1}`$ the list
consists of the two-row Specht modules, including the trivial
representation. In types $`B_n`$ and $`C_n`$ it consists of the inflated
two-row Specht modules and the signed subset representations. In type
$`D_n`$, for $`n\ge4`$, it consists of the inflated two-row Specht modules,
the restrictions of the signed subset representations outside middle
degree, and the two complement eigenspaces in middle degree.

**Proof.** Label the given base by the indices of the standard Cartan
matrix. Write $`u_i`$ for the coordinate vectors. For type $`A`$ take the
coordinate simple roots $`u_i-u_{i+1}`$. For types $`B`$ and $`C`$ take the
same chain of differences and append $`u_n`$ or $`2u_n`$, respectively.
For type $`D`$ append $`u_{n-1}+u_n`$ to the chain of differences.
The corresponding coroot functionals are the coordinate differences
and, for the appended root, twice the last coordinate, the last
coordinate, or the sum of the last two coordinates, respectively.
Evaluation gives the standard Cartan matrices in each case.

Send the given simple-root basis to these coordinate vectors. The map
is injective since the coordinate coroot functionals pull back to the
simple coroot functionals, which separate points. Equality of Cartan
matrices gives equivariance for each simple reflection. The coordinate
reflections are adjacent transpositions, together with the last flip
in types $`B`$ and $`C`$, or the last transposition with both signs changed
in type $`D`$. In type $`A`$ a permutation fixing all differences in the
chain fixes each endpoint of each difference. In types $`B`$ and $`C`$ the
last root and the differences span the coordinate space. In type $`D`$
the last difference and the appended root recover the last coordinate
vector by taking half their difference, so the simple roots again span.
Thus the coordinate actions on the images are faithful.

Adjacent transpositions generate the symmetric group. Conjugates of the
last flip give all individual flips in types $`B`$ and $`C`$. In type $`D`$,
the product of the last two simple coordinate transformations is a
double flip, and its conjugates generate the even diagonal subgroup.
The simple reflections generate the Weyl group of the prescribed base.
The two faithful actions therefore identify the Weyl groups and
intertwine their labelled simple reflections.

The first two unsigned simple reflections, whenever present, are
adjacent and generate the permutations on a coordinate triple. The
last transposition and the last flip in types $`B`$ and $`C`$ form the
second required adjacent pair. The sign exclusions from the definition
of petite therefore imply the coordinate hypotheses of the
[[node:unitary_shimura.petite_classical_weyl_comparison|symmetric and signed classifications]]
and the [[node:unitary_shimura.petite_even_signed_permutation_group|even signed classification]].
The [[node:unitary_shimura.signed_subset_representations|induced function realization]]
identifies the signed subset representations with the representations
$`(a)\times(b)`$ of the paper. Its middle-degree complement eigenspaces
are the two irreducible summands upon restriction to the even group.
$`\square`$
