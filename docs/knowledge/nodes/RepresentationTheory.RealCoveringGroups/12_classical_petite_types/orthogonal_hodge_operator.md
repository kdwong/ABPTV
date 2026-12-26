---
id: unitary_shimura.orthogonal_hodge_operator
title: The middle-degree Hodge operator for the special orthogonal group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.exterior_tensor_orbit_deletion
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalHodgeOperator
  declarations:
  - Langlands.RealCoveringGroups.orthogonalHodgeOperator
  - Langlands.RealCoveringGroups.orthogonalHodgeOperator_intertwines
  - Langlands.RealCoveringGroups.orthogonalHodgeSign
  - Langlands.RealCoveringGroups.orthogonalHodgeSign_eq_one_or_neg_one
  - Langlands.RealCoveringGroups.orthogonalHodgeOperator_basis
  - Langlands.RealCoveringGroups.orthogonalHodgeOperator_sq
  - Langlands.RealCoveringGroups.exists_orthogonalHodgeEigenIntertwiningMap
verification:
  alignment: pending
---

# The middle-degree Hodge operator for the special orthogonal group

Let $`J`$ be a finite ordered set of cardinality $`2k`$, and let $`U=\mathbb C^J`$.
Equip $`U`$ with the complex bilinear extension of the real coordinate dot
product. Write $`e_S`$ for the ordered coordinate exterior product indexed by
a subset $`S\subseteq J`$, and write $`\omega=e_J`$. On $`\bigwedge^k U`$ use
the bilinear form $`B`$ induced by the dot product. Thus the matrix of
$`B`$ in the basis $`(e_S)_{|S|=k}`$ is the identity. For $`x,y\in\bigwedge^k U`$,
let $`b(x,y)`$ be the coefficient of $`\omega`$ in $`x\wedge y`$.

**Proposition.** There is a unique complex-linear operator $`*`$ on
$`\bigwedge^k U`$ satisfying $`B(y,*x)=b(x,y)`$ for all $`x,y`$. The operator
commutes with the exterior power action of $`\mathrm{SO}(J,\mathbb R)`$.
For every $`k`$-element subset $`S\subseteq J`$,

$$
  *e_S=\varepsilon(S)e_{J\setminus S},
  \qquad
  e_S\wedge e_{J\setminus S}=\varepsilon(S)\omega,
  \qquad \varepsilon(S)\in\lbrace1,-1\rbrace.
$$

Moreover $`*^2=(-1)^k\mathrm{id}`$.

**Proof.** Since the $`e_S`$ are orthonormal for $`B`$, the coordinate of $`*x`$
at $`S`$ must be $`b(x,e_S)`$. These coordinates define the unique operator.
On decomposable exterior products the form $`B`$ is the determinant of
the matrix of pairwise dot products. Hence the special orthogonal
action preserves $`B`$. The action preserves $`b`$ because the determinant
on $`U`$ is one. The identity defining $`*`$ and nondegeneracy of $`B`$ then
give equivariance.

If two coordinate subsets intersect, the product of their exterior
vectors vanishes. Two disjoint $`k`$-element subsets of $`J`$ are
complementary. Their ordered exterior products multiply to $`\omega`$
with the sign of the permutation that orders their concatenation.
Exchanging the two blocks of $`k`$ elements has sign
$`(-1)^{k^2}=(-1)^k`$. It follows that
$`\varepsilon(J\setminus S)=(-1)^k\varepsilon(S)`$. Applying the basis
formula twice gives $`*^2=(-1)^k\mathrm{id}`$.
$`\square`$

**Corollary.** An irreducible compact type embedded in the middle
exterior power admits an injective intertwiner into an eigenspace
of $`*`$ with eigenvalue $`a`$ satisfying $`a^2=(-1)^k`$.

**Proof.** Given an embedding $`f`$, let $`c=i^k`$. The maps
$`cf+*f`$ and $`-cf+*f`$ are intertwiners by equivariance of $`*`$.
The identity $`*^2=c^2\mathrm{id}`$ places their images in the
$`c`$ and $`-c`$ eigenspaces, respectively. Their difference is $`2cf`$,
so at least one is nonzero. Irreducibility of the domain makes
that intertwiner injective. $`\square`$
