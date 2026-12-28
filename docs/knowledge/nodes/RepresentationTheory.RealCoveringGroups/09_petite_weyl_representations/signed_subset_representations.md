---
id: unitary_shimura.signed_subset_representations
title: Signed subset representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.subset_permutation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Section 9.1, p. 727, and the classical constituent calculation for Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.IndexTwoEigenspaces
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetRepresentations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetDuality
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedPermutationGenerators
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetForkReflection
  declarations:
  - Langlands.RealCoveringGroups.signedSubsetRepresentation
  - Langlands.RealCoveringGroups.evenSignedPermutation
  - Langlands.RealCoveringGroups.subsetSign_compl_eq_total_mul
  - Langlands.RealCoveringGroups.signedSubsetRepresentation_irreducible
  - Langlands.RealCoveringGroups.evenSignedSubsetEigenspaceSelfDual
  - Langlands.RealCoveringGroups.signedSubsetRepresentation_even_irreducible
  - Langlands.RealCoveringGroups.signedSubsetRepresentation_eq_zero_of_adjacent_swaps
  - Langlands.RealCoveringGroups.signedSubsetRepresentation_eq_zero_of_swap_flip
  - Langlands.RealCoveringGroups.signedSubsetRepresentation_eq_zero_of_swap_twisted_swap
  - Langlands.RealCoveringGroups.signEquivariantEigenspace_irreducible
  - Langlands.RealCoveringGroups.subsetComplementLinearEquiv
  - Langlands.RealCoveringGroups.subsetComplementLinearEquiv_sign_equivariant
  - Langlands.RealCoveringGroups.evenSignedSubsetEigenspace
  - Langlands.RealCoveringGroups.evenSignedSubsetEigenspace_irreducible
  - Langlands.RealCoveringGroups.evenSignedSubsetEigenspaces_inf_sup
  - Langlands.RealCoveringGroups.signedPermutation_subgroup_eq_top_of_simple_generators
verification:
  alignment: pending
---

# Signed subset representations

**Definition.** Let $`I`$ be a finite set of size $`n`$ and $`0\leq k\leq n`$. Let $`Q_k`$ be the space of complex coefficient functions on the $`k`$-element subsets of $`I`$. The signed permutation group is $`B_I=\lbrace\pm1\rbrace^{I}\rtimes\mathfrak S_I`$, where a permutation acts on sign functions by inverse substitution. An element $`(\varepsilon,p)\in B_I`$ acts on $`Q_k`$ by

$$
((\varepsilon,p)f)(S)=\chi_S(\varepsilon)f(p^{-1}S),
\qquad \chi_S(\varepsilon)=\prod_{i\in S}\varepsilon_i.
$$

Let $`D_I`$ be the kernel of the total sign character $`\chi_I`$.

**Proposition.** Let $`A\subseteq I`$ have cardinality $`k`$, and write $`H_A`$
for its stabilizer in $`B_I`$. The representation $`Q_k`$ is isomorphic to
the induced representation of the character $`\chi_A`$ of $`H_A`$.
Under $`H_A=B_{I\setminus A}\times B_A`$, the character is the tensor
product of the trivial character with the total sign on $`B_A`$.

**Proof.** Realize induction for finite groups as the space of functions
$`f:B_I\to\mathbb C`$ satisfying $`f(hg)=\chi_A(h)f(g)`$ for $`h\in H_A`$,
with action by right translation. For $`v\in Q_k`$ set
$`f_v(g)=(gv)(A)`$. The formula for $`Q_k`$ proves the equivariance
condition and the intertwining identity. Left cosets of $`H_A`$
have unsigned representatives indexed by the subsets $`g^{-1}A`$.
For an unsigned representative $`g`$, one has $`f_v(g)=v(g^{-1}A)`$.
The values at these representatives can be prescribed arbitrarily and
determine the induced function. Thus $`v\mapsto f_v`$ is an isomorphism.
The finite-index induction–coinduction isomorphism identifies this
function space with the induced representation.
$`\square`$

**Lemma.** For $`I=\lbrace1,\ldots,n\rbrace`$ with $`n\geq1`$, the adjacent coordinate transpositions and the sign change at $`n`$ generate $`B_I`$.

**Proof.** The adjacent transpositions generate $`\mathfrak S_I`$. Conjugating the sign change at $`n`$ by this permutation subgroup gives every individual coordinate sign change. These sign changes generate $`\lbrace\pm1\rbrace^{I}`$. The two subgroups generate the semidirect product. $`\square`$

**Lemma.** The characters $`\chi_S`$ and $`\chi_T`$ agree on the full diagonal sign subgroup precisely when $`S=T`$. They agree on the even diagonal sign subgroup precisely when $`S=T`$ or $`T=I\setminus S`$. In particular, a coefficient on a pair of subset indices $`(S,T)`$ with character $`\chi_S\chi_T`$ can be nonzero in a fixed vector exactly for equal indices in the full case and for equal or complementary indices in the even case.

**Proof.** If membership of some $`i`$ differs in $`S`$ and $`T`$, the sign change at $`i`$ distinguishes their characters. If membership agrees at some other $`j`$, changing both signs at $`i`$ and $`j`$ distinguishes the characters by an even element. Thus equality on the even subgroup requires equality of the subsets or opposite membership at every index. Conversely $`\chi_{I\setminus S}=\chi_I\chi_S`$ since the signs square to one. The last assertion follows by evaluating the fixed-vector equation at each pair of indices. $`\square`$

**Proposition.** The representation $`Q_k`$ is irreducible over $`B_I`$. Its restriction to $`D_I`$ is irreducible for $`2k\ne n`$. If $`n>0`$ and $`2k=n`$, its restriction to $`D_I`$ is the direct sum of the two nonzero irreducible eigenspaces of the complement involution $`Cf(S)=f(I\setminus S)`$.

**Proof.** In the first two cases the preceding lemma gives distinct diagonal characters on all coordinate lines. From a vector in an invariant subspace, one may isolate a nonzero coordinate by successive applications of a scalar multiple of $`d-\chi_T(d)\mathrm{id}`$, with $`d`$ a diagonal element separating the chosen coordinate from $`T`$. The permutations act transitively on subsets of size $`k`$. Thus an invariant subspace containing a coordinate line contains all of them.

For arbitrary complementary sizes $`k`$ and $`n-k`$, the map $`C\colon Q_k\to Q_{n-k}`$ given by complementation satisfies $`C\rho_k(g)=\chi_I(g)\rho_{n-k}(g)C`$. Indeed, permutation commutes with complementation and the character changes by the total sign. In middle degree the two eigenspaces are therefore $`D_I`$-invariant. They are nonzero because no subset of a nonempty set equals its complement. The maps $`(1\pm C)/2`$ give the direct sum. For a nonzero vector in either eigenspace, its $`B_I`$-translates span $`Q_k`$ by irreducibility. Projection to that eigenspace annihilates the odd translates and fixes the even translates. The even translates therefore span the eigenspace. This proves its irreducibility. $`\square`$

**Lemma.** The pure swaps $`(a,b)`$ and $`(b,c)`$ on three distinct coordinates have no common negative eigenvector in $`Q_k`$. A pure swap $`(a,b)`$ and the coordinate sign change at $`b`$ also have no common negative eigenvector in $`Q_k`$.

**Proof.** In the first case a simultaneous negative eigenvector is negative under the third swap $`(a,c)`$ as well, since $`(a,c)=(a,b)(b,c)(a,b)`$. For each subset at least two of the three coordinates have the same membership, so one of the swaps fixes the subset. Its coefficient is both equal and opposite to itself. In the second case a nonzero coefficient requires membership of $`b`$. Antisymmetry under the swap requires membership of $`b`$ in the swapped subset as well, hence membership of $`a`$ in the original subset. The swap therefore fixes the subset, and the coefficient vanishes. $`\square`$

**Lemma.** Let $`a,b,c`$ be distinct coordinates. Write $`s_j`$ for the sign change at coordinate $`j`$. The adjacent reflections $`(a,b)`$ and $`s_bs_c(b,c)`$ have no common negative eigenvector in $`Q_k`$.

**Proof.** Conjugation by $`s_c`$ fixes $`(a,b)`$ and sends $`s_bs_c(b,c)`$ to $`(b,c)`$. A simultaneous negative eigenvector would therefore give a simultaneous negative eigenvector for the two unsigned swaps. The preceding lemma excludes such a vector. $`\square`$

**Proposition.** If $`2k=n`$ and $`t^2=1`$, the $`t`$-eigenspace of the
complement operator on $`Q_k`$ is self-dual as a $`D_I`$-representation.
The same bilinear form gives self-duality after restriction along any
group homomorphism to $`D_I`$.

**Proof.** The form $`(f,g)=\sum_{|S|=k}f(S)g(S)`$ is preserved by signed
permutations. Reindexing by complements gives $`(Cf,g)=(f,Cg)`$.
For $`Cf=tf`$ and arbitrary $`g`$, let $`g_t=(g+tCg)/2`$. Then $`Cg_t=tg_t`$
and $`(f,g_t)=(f,g)`$. Therefore a vector in the radical of the restricted
form pairs to zero with every vector of $`Q_k`$, so it vanishes.
The induced linear map to the dual is equivariant and injective.
It is an isomorphism by finite dimensionality. $`\square`$

The earlier Lean edition contains supporting arguments in [`SignedSubsetInduction.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SignedSubsetInduction.lean).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/09_petite_weyl_representations/signed_subset_representations.md) includes supplementary proofs for this entry.
