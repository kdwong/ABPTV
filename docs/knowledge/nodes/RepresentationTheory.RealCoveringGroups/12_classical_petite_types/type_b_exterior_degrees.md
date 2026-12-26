---
id: unitary_shimura.type_b_exterior_degrees
title: Diagonal sign characters in type B exterior degrees
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.orthogonal_product_split_diagonal
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorDegrees
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBExteriorTensorFixedSupport
  declarations:
  - Langlands.RealCoveringGroups.typeB_exteriorDegrees_of_trivial_sign_character
  - Langlands.RealCoveringGroups.typeBExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.mem_typeBExteriorTensor_invariants_iff
  - Langlands.RealCoveringGroups.typeB_exteriorTensor_support_of_bounded_degrees
  - Langlands.RealCoveringGroups.typeB_exteriorTensor_degrees_of_nonzero_invariant
verification:
  alignment: pending
---

# Diagonal sign characters in type B exterior degrees

**Proposition.** Let $`J`$ be a finite ordered set and put $`J^+=\lbrace*\rbrace\sqcup J`$,
with $`*`$ preceding $`J`$. Let $`N`$ be the stabilizer of the split diagonal
directions in $`\mathrm{SO}(J^+)\times\mathrm{SO}(J)`$, and let
$`M`$ be the kernel of its action on these directions. In the exterior
tensor representation $`\bigwedge^r\mathbb C^{J^+}\otimes \bigwedge^s\mathbb C^J`$ of $`N`$, the space of $`M`$-fixed vectors has basis
the coordinate tensors $`e_S\otimes e_T`$ for which $`S\cap J=T`$ or
$`S\cap J=J\setminus T`$.

**Proof.** The group $`M`$ acts by all simultaneous determinant-one
diagonal signs on the shared coordinates and fixes the additional
coordinate. Each coordinate tensor is an eigenvector of this action.
Its character on the tuple of signs $`d`$ is
$`\prod_{j\in S\cap J}d_j\prod_{j\in T}d_j`$.
The determinant-one sign criterion shows that this character is trivial
precisely for the two stated possibilities. $`\square`$

**Proposition.** Let $`J`$ be a finite set of cardinality $`n`$ and let
$`J^+=J\sqcup\lbrace*\rbrace`$. Let $`S\subseteq J^+`$ and $`T\subseteq J`$ have
cardinalities $`r`$ and $`s`$, respectively, where $`2r\le n+1`$ and $`2s\le n`$.
Put $`R=S\cap J`$. Suppose that, for every choice $`(d_j)_{j\in J}`$ of
signs with $`\prod_{j\in J} d_j=1`$, one has

$$
\left(\prod_{j\in R}d_j\right)\left(\prod_{j\in T}d_j\right)=1.
$$

Then either $`R=T`$ and $`r=s+1_S(*)`$, or $`T=J\setminus R`$, $`*\notin S`$,
$`r=\lfloor(n+1)/2\rfloor`$, and $`s=\lfloor n/2\rfloor`$.

**Proof.** The determinant-one sign criterion applied to $`R,T`$ gives
$`R=T`$ or $`T=J\setminus R`$. In the first case $`r=s+1_S(*)`$.
In the second case $`r+s=n+1_S(*)`$. The degree bounds give
$`r\le\lfloor(n+1)/2\rfloor`$, $`s\le\lfloor n/2\rfloor`$, and hence
$`r+s\le n`$. Consequently $`*\notin S`$ and both upper bounds are attained.
$`\square`$

**Corollary.** Suppose $`2r\le n+1`$ and $`2s\le n`$. If the exterior
tensor in degrees $`r,s`$ has a nonzero $`M`$-fixed vector, then
$`r=s`$ or $`r=s+1`$.

**Proof.** Apply the proposition to a nonzero coordinate coefficient
of the fixed vector. If the shared subsets agree, the difference of
the two degrees is $`1_S(*)`$. If they are complementary, the difference
is $`\lfloor(n+1)/2\rfloor-\lfloor n/2\rfloor\in\lbrace0,1\rbrace`$.
$`\square`$
