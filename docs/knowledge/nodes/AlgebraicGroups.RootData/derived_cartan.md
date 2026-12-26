---
id: root_data.derived_cartan
title: The Cartan subalgebra in the derived ideal
kind: theorem
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
- AlgebraicGroups.RootData
uses: []
generality:
  reviewed: true
  prompt: Is the Cartan in the ideal constructed from the original Cartan, rather than separately
    assumed?
  verdict: The intersection uses the original subalgebra and ideal inclusions. The general assertion
    assumes only that the ideal and center span the Lie algebra. For the derived ideal of a reductive
    Lie algebra this follows from the previously proved decomposition.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: The normalization following equation (4.3), p. 710; reduction from a reductive Lie algebra
      to its derived algebra
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.DerivedCartan
  declarations:
  - Langlands.RootData.center_le_of_isCartanSubalgebra
  - Langlands.RootData.exists_mem_center_add_mem_cartan_comap
  - Langlands.RootData.isCartanSubalgebra_comap_ideal
  - Langlands.RootData.isTriangularizable_comap_ideal
  - Langlands.RootData.mem_rootSpace_comap_ideal_of_mem
  - Langlands.RootData.mem_weightSpace_comap_ideal_iff
---

# The Cartan subalgebra in the derived ideal

**Relation to ABPTV.** This is a structural reduction for the normalized root homomorphisms following ABPTV (4.3), p. 710. It is not a separately numbered theorem in that paper. The terms Cartan subalgebra, Lie ideal and generalized eigenspace have their usual Lie-theoretic meanings.

Let $`k`$ be a field and $`\mathfrak g`$ a Lie algebra over $`k`$. Its center is

$$
Z(\mathfrak g)=\lbrace z\in\mathfrak g:[z,x]=0\text{ for every }x\in\mathfrak g\rbrace.
$$

A Cartan subalgebra is a nilpotent Lie subalgebra equal to its normalizer, where

$$
N_{\mathfrak g}(\mathfrak a)=\lbrace x\in\mathfrak g:[x,\mathfrak a]\subseteq\mathfrak a\rbrace.
$$

For an endomorphism $`T`$ of a finite-dimensional vector space, the generalized eigenspace for $`c\in k`$ is $`\bigcup_{n\geq0}\ker(T-c\mathrm{id})^n`$. The adjoint action of a subalgebra is triangularizable over $`k`$ if the generalized eigenspaces of every one of its elements span the ambient Lie algebra.

**Theorem.** Let $`\mathfrak a`$ be a Cartan subalgebra of $`\mathfrak g`$, and let $`\mathfrak i`$ be a Lie ideal satisfying

$$
Z(\mathfrak g)+\mathfrak i=\mathfrak g.
$$

Then $`Z(\mathfrak g)\subseteq\mathfrak a`$,

$$
\mathfrak a=Z(\mathfrak g)+(\mathfrak a\cap\mathfrak i),
$$

and $`\mathfrak a\cap\mathfrak i`$, regarded as a subalgebra of $`\mathfrak i`$, is a Cartan subalgebra. If $`\mathfrak g`$ is finite dimensional and the adjoint action of $`\mathfrak a`$ on $`\mathfrak g`$ is triangularizable over $`k`$, the adjoint action of $`\mathfrak a\cap\mathfrak i`$ on $`\mathfrak i`$ is triangularizable over $`k`$.

For every function $`\chi:\mathfrak a\to k`$, every $`X\in\mathfrak i`$ in its simultaneous generalized eigenspace in $`\mathfrak g`$ belongs to the simultaneous generalized eigenspace in $`\mathfrak i`$ for $`\chi|_{\mathfrak a\cap\mathfrak i}`$. If $`\chi`$ is linear and vanishes on $`Z(\mathfrak g)`$, the ordinary eigenspace equations are equivalent:

$$
[h,X]=\chi(h)X\quad(h\in\mathfrak a)
\quad\Longleftrightarrow\quad
[y,X]=\chi(y)X\quad(y\in\mathfrak a\cap\mathfrak i).
$$

**Proof.** Every central element normalizes $`\mathfrak a`$, and hence belongs to $`\mathfrak a`$. Write $`h\in\mathfrak a`$ as $`h=z+y`$ with $`z\in Z(\mathfrak g)`$ and $`y\in\mathfrak i`$. Since $`z\in\mathfrak a`$, one has $`y\in\mathfrak a\cap\mathfrak i`$, which proves the asserted decomposition.

Put $`\mathfrak b=\mathfrak a\cap\mathfrak i`$. As a subalgebra of the nilpotent Lie algebra $`\mathfrak a`$, the Lie algebra $`\mathfrak b`$ is nilpotent. Suppose that $`x\in\mathfrak i`$ normalizes $`\mathfrak b`$. For every $`h=z+y\in\mathfrak a`$ as above,

$$
[x,h]=[x,y]\in\mathfrak b\subseteq\mathfrak a.
$$

Thus $`x\in N_{\mathfrak g}(\mathfrak a)=\mathfrak a`$, so $`x\in\mathfrak b`$. This proves that $`\mathfrak b`$ is a Cartan subalgebra of $`\mathfrak i`$.

For every $`x\in\mathfrak b`$, the endomorphism $`\mathrm{ad}(x)`$ of $`\mathfrak i`$ is the restriction of the corresponding endomorphism of $`\mathfrak g`$ to an invariant subspace. Triangularizability in finite dimension is preserved by such restriction.

For $`X\in\mathfrak i`$, the original inclusion of $`\mathfrak i`$ into $`\mathfrak g`$ commutes with the adjoint endomorphism of each $`y\in\mathfrak b`$, and hence with every power of that endomorphism minus a scalar. Injectivity of the inclusion therefore proves the generalized eigenspace assertion. For the ordinary equations, write $`h=z+y`$ as before. When $`\chi(z)=0`$, one has $`[h,X]=[y,X]`$ and $`\chi(h)=\chi(y)`$, which proves the equivalence. $`\square`$

For a finite-dimensional reductive Lie algebra in characteristic zero, take $`\mathfrak i=[\mathfrak g,\mathfrak g]`$. The center--derived decomposition then gives the required spanning identity. The identification of this Cartan with the algebraic torus in the full ABPTV setting remains a separate assertion.
