---
id: unitary_shimura.petite_even_signed_permutation_group
title: The three-coordinate sign condition for even signed permutation groups
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.petite_signed_permutation_group
  - unitary_shimura.signed_subset_representations
  - unitary_shimura.petite_classical_weyl_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteEvenSigned
  declarations:
    - Langlands.RealCoveringGroups.evenSignedPermutation_trivial_or_twoRow_or_subset
    - Langlands.RealCoveringGroups.petiteWeylRepresentation_evenSigned_trivial_or_twoRow_or_subset
    - Langlands.RealCoveringGroups.evenSignedPermutation_trivial_or_twoRow_or_subset_of_card
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The three-coordinate sign condition for even signed permutation groups

Let $`I`$ be a finite set of cardinality $`n\ge4`$, and let $`W^+`$ be the
subgroup of the signed permutation group $`W`$ consisting of permutations
with an even number of sign changes.

**Proposition.** Let $`V`$ be an irreducible complex representation of
$`W^+`$ whose restriction to the unsigned permutations of every
three-element subset excludes sign. Then $`V`$ is an inflated two-row
Specht module, a restriction of a signed subset representation of degree
$`k\ne n/2`$, or one of the two complement eigenspaces in the restriction
of the signed subset representation of degree $`n/2`$.

**Proof.** Coinduce $`V`$ to $`W`$, using functions $`f\colon W\to V`$ with
$`f(hg)=hf(g)`$ for $`h\in W^+`$. The action of $`W`$ is by right translation.
Fix a coordinate triple and choose a coordinate outside it. The flip
$`t`$ of that coordinate commutes with the permutations of the triple.
The values at $`1`$ and $`t`$ determine each coinduced function, and
evaluation at those two elements intertwines the action of the
permutations of the triple. The coinduced representation therefore
excludes sign on that triple, and conjugacy gives the exclusion on all
unsigned triples.

Choose an irreducible subrepresentation of the coinduced representation.
Evaluation at $`1`$ gives a nonzero map from its restriction to $`V`$.
Indeed, a nonzero function has a nonzero value somewhere, and a
suitable right translate has a nonzero value at $`1`$. The map is
surjective by irreducibility of $`V`$. The three-coordinate classification
for $`W`$ applies to the chosen subrepresentation. If its diagonal
character is trivial or total sign, the even diagonal subgroup acts
trivially on the quotient $`V`$. The symmetric-group classification
therefore applies to $`V`$. In the other case, $`V`$ is an irreducible
quotient of the restriction of a signed subset representation. Outside
middle degree this restriction is irreducible. In middle degree it is
the direct sum of its two irreducible complement eigenspaces, and
evaluation is nonzero on at least one of them. $`\square`$

**Corollary.** Let $`V`$ be an irreducible petite representation of a
Weyl group with a specified base. Suppose a Weyl-group identification
with $`W^+`$ carries some adjacent simple-root pair to two distinct
unsigned transpositions on a coordinate triple. Then the same list
holds under this identification.

**Proof.** The [[node:unitary_shimura.petite_classical_weyl_comparison|rank-two sign comparison]]
gives the absence of a common negative eigenvector for the two
transpositions. Conjugation by unsigned permutations gives the
exclusion on all coordinate triples. The proposition applies. $`\square`$

**Remark.** The same list holds for $`n=3`$. In this case the simultaneous
change of all three signs belongs to $`W\setminus W^+`$ and commutes with
every unsigned permutation. It therefore serves as the second coset
representative in the coinduction argument. The sign exclusion holds on
both cosets, and the restriction argument applies unchanged.
