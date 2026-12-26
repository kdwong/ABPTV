---
id: unitary_shimura.petite_signed_permutation_group
title: The rank-two sign conditions for signed permutation groups
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.petite_symmetric_group
  - unitary_shimura.signed_subset_representations
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSignedWeights
  declarations:
    - Langlands.RealCoveringGroups.signedPermutation_constant_weight_or_subset
    - Langlands.RealCoveringGroups.signedPermutation_trivial_or_twoRow_or_subset
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The rank-two sign conditions for signed permutation groups

Let $`I`$ be a finite set of cardinality $`n`$. Write $`W=(\lbrace\pm1\rbrace^I) \rtimes\mathfrak S_I`$ for its signed permutation group. For $`S\subseteq I`$,
let $`\chi_S`$ denote the character $`\epsilon\mapsto\prod_{i\in S}\epsilon_i`$
of the diagonal sign subgroup. The signed subset representation of degree
$`k`$ has a basis indexed by the $`k`$-element subsets, with $`\mathfrak S_I`$
permuting the basis and the diagonal subgroup acting on the basis vector
at $`S`$ by $`\chi_S`$.

**Proposition.** Let $`V`$ be an irreducible complex representation of $`W`$
whose restriction to the unsigned permutations of any three distinct
coordinates excludes sign. Then the diagonal subgroup acts on $`V`$ by
$`\chi_\varnothing`$ or $`\chi_I`$, or $`V`$ is isomorphic to a signed subset
representation of degree $`0<k<n`$. If, in addition, there is no nonzero
simultaneous negative eigenvector of a transposition and the flip of one
of its coordinates, for any such pair, then $`V`$ is an inflated two-row
Specht module or a signed subset representation of degree $`0\le k\le n`$.
The inflated trivial module is included among the two-row modules.

**Proof.** The commuting diagonal involutions admit a common nonzero
eigenvector. Its eigenvalues determine a subset $`S`$ and hence the
character $`\chi_S`$. Permutations carry the $`\chi_S`$-weight space to the
$`\chi_{gS}`$-weight space. If $`S`$ is empty or full, the weight space is
$`W`$-invariant and equals $`V`$.

Suppose $`S`$ is proper and nonempty. Let $`a,b`$ be distinct coordinates in
the same part of the partition $`I=S\sqcup S^c`$, and let $`c`$ belong to the
other part. If $`w`$ is a vector of weight $`\chi_S`$ alternating under the
transposition $`s_{ab}`$, the three-coordinate sign relation gives
$`s_{ac}w+s_{bc}w=w`$. The flip of $`c`$ acts on the left and right sides
by opposite scalars, so $`w=0`$. Thus every transposition preserving $`S`$
fixes the weight space pointwise. For a fixed nonzero vector of weight
$`\chi_S`$, its unsigned translates are therefore indexed by the subsets
of size $`|S|`$. Sending the corresponding subset basis vectors to those
translates defines a nonzero intertwining map. The signed subset
representation and $`V`$ are irreducible, so this map is an isomorphism.

When the diagonal character is $`\chi_\varnothing`$, the representation
factors through $`\mathfrak S_I`$, and the three-coordinate condition
gives an inflated two-row Specht module. When the diagonal character is
$`\chi_I`$, each coordinate flip acts by $`-1`$ on all of $`V`$. The second
sign condition therefore makes every transposition act trivially.
Irreducibility then identifies $`V`$ with the signed subset representation
of degree $`n`$. $`\square`$
