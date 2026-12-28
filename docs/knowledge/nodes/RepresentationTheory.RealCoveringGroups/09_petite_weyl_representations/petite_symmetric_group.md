---
id: unitary_shimura.petite_symmetric_group
title: The three-coordinate sign condition for symmetric groups
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.two_row_polytabloids
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSymmetric
  declarations:
    - Langlands.RealCoveringGroups.ExcludesTripleSign.trivial_or_twoRow
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The three-coordinate sign condition for symmetric groups

**Proposition.** Let $`I`$ be a finite set and let $`V`$ be an irreducible complex
representation of $`\mathfrak S_I`$. Suppose that the sign character is absent
on restriction to the permutations of any three distinct elements of $`I`$.
Then $`V`$ is trivial or is isomorphic to the Specht module of shape
$`(|I|-k,k)`$ for some $`1\le k\le |I|/2`$. The latter is realized as the
kernel of deletion from the permutation representation on the $`k`$-element
subsets to that on the $`(k-1)`$-element subsets.

**Proof.** Write $`s_{ab}`$ for the transposition of $`a`$ and $`b`$. Choose a
nonzero $`v\in V`$ and a maximal number $`k`$ of disjoint pairs $`(a_i,b_i)`$
such that $`s_{a_i b_i}v=-v`$ for every $`i`$. Put $`B=\lbrace b_1,\ldots,b_k\rbrace`$.
Every transposition of two unused elements fixes $`v`$. Indeed, the
difference of its translate of $`v`$ and $`v`$, if nonzero, would alternate
under $`k+1`$ disjoint transpositions.

If $`s_{ab}w=-w`$ and $`a,b,c`$ are distinct, the vector
$`w-s_{ac}w-s_{bc}w`$ alternates under both $`s_{ab}`$ and $`s_{ac}`$, by the
relations in $`\mathfrak S_{\lbrace a,b,c\rbrace}`$. Hence

$$
s_{ac}w+s_{bc}w=w.
$$

For two disjoint pairs $`(a,b)`$ and $`(c,d)`$ under which $`v`$ alternates,
applying this relation to the triples $`\lbrace a,b,c\rbrace`$ and $`\lbrace c,d,b\rbrace`$
gives $`s_{ac}v=s_{bd}v`$. Thus simultaneous interchange of the two
pairs fixes $`v`$.

Choose an invariant positive definite Hermitian form, linear in its
second argument, and set $`\ell(w)=\langle v,w\rangle`$. Let $`g`$ preserve
$`B`$ as a set. Right multiplication by simultaneous interchanges of
pairs reduces $`g`$ to a permutation fixing $`B`$ pointwise and preserves
$`gv`$. If this permutation moves $`a_i`$ to $`x\ne a_i`$, put
$`q=s_{a_i x}g`$. Then $`q`$ fixes $`a_i`$ and $`b_i`$, so $`qv`$ alternates under
$`s_{a_i b_i}`$. The three-coordinate relation applied to $`qv`$, together
with $`\ell(s_{a_i b_i}w)=-\ell(w)`$, gives

$$
\ell(gv)=\ell(s_{a_i x}qv)=\tfrac12\ell(qv).
$$

The number of moved coordinates strictly decreases in this step. The
remaining permutation fixes every chosen endpoint and consequently
fixes $`v`$. It follows that $`\ell(gv)>0`$ for every element of the
setwise stabilizer of $`B`$.

Summing the translates of $`\ell`$ over this stabilizer gives an
invariant functional $`\ell'`$ with $`\ell'(v)>0`$. For every $`k`$-element
subset $`T`$, choose $`g_T`$ such that $`g_T B=T`$. The map
$`w\mapsto (T\mapsto\ell'(g_T^{-1}w))`$ is independent of these choices
and intertwines the actions. Its value on $`v`$ is nonzero. If $`k=0`$,
the target is the trivial representation. If $`k>0`$, the image of $`v`$
after deletion still alternates under the $`k`$ chosen transpositions.
Every $`(k-1)`$-element subset misses both endpoints of at least one
pair, and that transposition fixes the subset. The corresponding
coefficient therefore vanishes. Irreducibility of $`V`$ implies that the
composition with deletion is zero, and irreducibility of the deletion
kernel gives the desired isomorphism. $`\square`$
