---
id: unitary_shimura.two_row_polytabloids
title: Two-row polytabloids and subset deletion
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.subset_permutation
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowDeletionSpan
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TwoRowPolytabloids
  declarations:
    - Langlands.RealCoveringGroups.subsetDeletion
    - Langlands.RealCoveringGroups.subsetDeletion_single
    - Langlands.RealCoveringGroups.subsetDeletion_precomp_perm
    - Langlands.RealCoveringGroups.twoRowPolytabloid
    - Langlands.RealCoveringGroups.twoRowPolytabloid_ne_zero
    - Langlands.RealCoveringGroups.twoRowPolytabloid_first_entries
    - Langlands.RealCoveringGroups.subsetDeletion_twoRowPolytabloid
    - Langlands.RealCoveringGroups.span_twoRowPolytabloids_eq_ker_subsetDeletion
    - Langlands.RealCoveringGroups.unsignedSubsetRepresentation
    - Langlands.RealCoveringGroups.twoRowDeletionKernel
    - Langlands.RealCoveringGroups.twoRowDeletionKernel_irreducible
    - Langlands.RealCoveringGroups.exteriorTensorDiagonal
    - Langlands.RealCoveringGroups.exteriorTensorDiagonal_isotropicWedgeSquare
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Two-row polytabloids and subset deletion

Let $`I`$ be a finite set of cardinality $`n`$. For each nonnegative integer
$`j`$, write $`P_j`$ for the complex vector space with basis the $`j`$-element
subsets of $`I`$. For $`j\geq 1`$, define the deletion map $`D_j:P_j\to P_{j-1}`$
by sending a basis subset $`S`$ to the sum of its subsets of cardinality
$`j-1`$.

Fix $`0\leq k\leq n/2`$ and disjoint ordered pairs $`(a_i,b_i)`$ in $`I`$,
for $`1\leq i\leq k`$. A tabloid of shape $`(n-k,k)`$ is a partition of
$`I`$ into an ordered pair of rows of the indicated cardinalities.
The second row thus identifies its basis vector with a basis vector of
$`P_k`$. The polytabloid determined by the given columns is the alternating
sum over the exchanges within each column. In $`P_k`$, this is the sum
over the subsets containing one member from every pair, with sign
$`(-1)^r`$ for a subset containing $`r`$ of the entries $`b_i`$.

When $`I`$ is ordered, write $`e_S`$ for the increasing coordinate wedge
in $`\bigwedge^k\mathbb C^I`$ indexed by $`S`$. The diagonal coordinate
map to $`P_k`$ extracts the coefficients at $`e_S\otimes e_S`$.

**Proposition.** Deletion commutes with the action of permutations of $`I`$.
Each such polytabloid is nonzero. If $`k\geq 1`$, the span of these
polytabloids equals $`\ker D_k`$. For every choice of $`c_i\in\mathbb C`$
with $`c_i^2=-1`$, the diagonal of $`w\otimes w`$, for
$`w=\bigwedge_{i=1}^k(e_{a_i}+c_i e_{b_i})`$, is the polytabloid
of the ordered pairs $`(a_i,b_i)`$.

**Proof.** The action of a permutation carries the subsets of a given
basis subset bijectively to the subsets of its image, proving equivariance.
The transversals obtained by distinct choices in the columns
are distinct. The choice of all the $`a_i`$ therefore has coefficient one.
Expanding $`w`$ by multilinearity gives one term per transversal. Its
coefficient in the increasing exterior basis is the product of the
$`c_i`$ for the chosen $`b_i`$, multiplied by the sign of the permutation
that orders the factors. The diagonal tensor coefficient is its square.
The ordering sign squares to one, and each chosen $`b_i`$ contributes
$`c_i^2=-1`$. This gives precisely the polytabloid coefficients.

For any $`(k-1)`$-element subset $`T`$, some column is disjoint from $`T`$,
since the columns are pairwise disjoint. Exchanging the choice in that
column preserves the condition that a transversal contain $`T`$ and
reverses its sign. The sum of the coefficients of the transversals
containing $`T`$, which is the coefficient of $`T`$ after deletion, is
therefore zero.

For the reverse inclusion, give $`P_j`$ the Hermitian inner product for
which the subset basis is orthonormal, and take $`D_0`$ to be zero.
We prove by induction on $`k`$ that a vector $`f\in\ker D_k`$ orthogonal
to all two-row polytabloids is zero. For $`k=0`$, the empty set gives
the sole polytabloid and spans $`P_0`$.

Let $`k\geq 1`$ and let $`a,b\in I`$ be distinct. For each $`(k-1)`$-element
subset $`U\subseteq I\setminus\lbrace a,b\rbrace`$, define

$$
g(U)=f(U\cup\lbrace a\rbrace)-f(U\cup\lbrace b\rbrace).
$$

Let $`\tau`$ exchange $`a`$ and $`b`$. The function $`f-f\circ\tau`$ is killed
by deletion, by equivariance. For $`k\geq 2`$, evaluate its deletion
at $`T\cup\lbrace a\rbrace`$ for a $`(k-2)`$-element subset $`T`$ of
$`I\setminus\lbrace a,b\rbrace`$. The term obtained by adjoining $`b`$ is zero,
since that subset is fixed by $`\tau`$. The remaining terms give
$`(D_{k-1}g)(T)`$. Thus $`g\in\ker D_{k-1}`$ on the smaller set.
For $`k=1`$ the same assertion follows from the convention for $`D_0`$.

Given any polytabloid on the smaller set, attach the column $`(a,b)`$
to its prescribed columns. The pairing of $`f`$ with the resulting
polytabloid equals the pairing of $`g`$ with the original polytabloid.
Indeed, the transversals choosing $`a`$ retain their signs and those
choosing $`b`$ reverse their signs. Since $`2(k-1)\leq n-2`$,
the induction hypothesis gives $`g=0`$.

Consequently, for each $`(k-1)`$-element subset $`U`$ of $`I`$, all values
$`f(U\cup\lbrace i\rbrace)`$ with $`i\notin U`$ are equal. Their sum is zero because
$`D_k f=0`$. Every $`k`$-element subset is obtained by adjoining one
element to a $`(k-1)`$-element subset, so $`f=0`$. The orthogonal complement
of the polytabloid span in $`\ker D_k`$ is therefore zero. This proves
the equality. $`\square`$

**Corollary.** For $`1\leq k`$ and $`2k\leq n`$, the symmetric-group representation on
$`\ker D_k`$ is irreducible.

**Proof.** Fix an ordered family of $`k`$ disjoint pairs, and let $`v`$ be its
polytabloid. In $`P_k`$, the common $`-1`$ eigenspace of the transpositions
exchanging the members of the pairs is $`\mathbb C v`$. Indeed, a $`k`$-element
subset that fails to meet every pair is fixed by the transposition of a
missed pair, so its coefficient in a common eigenvector is zero. The
remaining subsets contain exactly one member of every pair. Their
coefficients are determined by the coefficient at the subset of the
first members, since exchanging one member changes the sign.

By Maschke's theorem, any invariant subspace of $`\ker D_k`$ admits an
invariant complement. The two components of $`v`$ in this direct sum are
common $`-1`$ eigenvectors, because the projections commute with the
symmetric-group action. At least one component is nonzero and hence spans
$`\mathbb C v`$. All ordered families of disjoint pairs are in one
symmetric-group orbit. Consequently the invariant summand containing $`v`$
contains every polytabloid, which proves the assertion by the proposition.
$`\square`$

**Corollary.** Let $`A\subseteq I`$ have cardinality less than $`k`$, where
$`1\leq k\leq n/2`$. Let $`G\leq\mathfrak S_I`$ contain every transposition
whose two entries belong to $`I\setminus A`$. Then the $`G`$-fixed subspace
of $`\ker D_k`$ is zero.

**Proof.** For each polytabloid, some column is disjoint from $`A`$.
Otherwise, choosing an element of $`A`$ from each column would give
an injection from the $`k`$ columns into $`A`$. The transposition in a
disjoint column belongs to $`G`$ and negates the polytabloid. Averaging
over $`G`$ is invariant under this transposition, so the average of
the polytabloid is zero. The polytabloids span $`\ker D_k`$, and the
average acts as the identity on the fixed subspace. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/two_row_polytabloids.md) includes supplementary proofs for this entry.
