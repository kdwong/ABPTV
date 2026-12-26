---
id: unitary_shimura.exterior_tensor_orbit_deletion
title: Diagonal image of an isotropic compact exterior tensor orbit
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.two_row_polytabloids
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitDeletion
  declarations:
  - Langlands.RealCoveringGroups.subsetDeletion_exteriorTensorDiagonal_eq_zero_of_isotropic
  - Langlands.RealCoveringGroups.specialOrthogonal_preserves_complex_dotProduct
  - Langlands.RealCoveringGroups.coordinatePairFactors_isotropic
  - Langlands.RealCoveringGroups.compactExteriorTensorOrbitSpan_le_comap_subsetDeletion
  - Langlands.RealCoveringGroups.diagonal_compactExteriorTensorOrbitInvariants_eq_subsetDeletion_ker
verification:
  alignment: pending
---

# Diagonal image of an isotropic compact exterior tensor orbit

Let $`n`$ and $`r`$ be integers with $`1\leq r`$ and $`2r\leq n`$. Let
$`P_r`$ be the space of complex functions on the $`r`$-element subsets
of $`\lbrace1,\ldots,n\rbrace`$. Let $`D_r:P_r\to P_{r-1}`$ be subset deletion,
so that $`(D_rf)(T)=\sum_{S\supset T} f(S)`$, where $`|S|=r`$.
The diagonal projection $`d`$ from
$`\bigwedge^r\mathbb C^n\otimes\bigwedge^r\mathbb C^n`$ to $`P_r`$
takes the coefficient of $`e_S\otimes e_S`$ at each $`S`$, where $`e_S`$
is the wedge of the coordinate vectors in increasing order.

**Proposition.** If $`v_1,\ldots,v_r\in\mathbb C^n`$ satisfy
$`\sum_i v_a(i)v_b(i)=0`$ for all $`a,b`$, then
$`d(w\otimes w)\in\ker D_r`$ for $`w=v_1\wedge\cdots\wedge v_r`$.
Suppose $`w`$ is the wedge of the vectors $`e_{a_j}+c_j e_{b_j}`$, where the
$`2r`$ indices are distinct and $`c_j^2=-1`$ for every $`j`$.
Let $`L`$ be the span of the $`\mathrm{SO}(n)`$-orbit of $`w\otimes w`$,
and let $`M`$ be the subgroup of determinant-one diagonal sign matrices
in $`\mathrm{SO}(n)`$.
Then $`d(L)\subseteq\ker D_r`$ and $`d(L^M)=\ker D_r`$. If $`2r<n`$, the restriction of $`d`$ to $`L^M`$
is a linear isomorphism onto $`\ker D_r`$.

**Proof.** Fix an $`(r-1)`$-element subset $`T`$. For each coordinate
$`i`$, let $`F(i)`$ be the determinant whose columns are the values of
the vectors $`v_a`$ at $`i`$ and then at the elements of $`T`$ in increasing
order. Expansion along the first column gives
$`F(i)=\sum_a \gamma_a v_a(i)`$, where the cofactors $`\gamma_a`$ are
independent of $`i`$. The isotropy assumptions give

$$
\sum_i F(i)^2
 = \sum_{a,b}\gamma_a\gamma_b \sum_i v_a(i)v_b(i)
 =0.
$$

For $`i\in T`$ a column is repeated and $`F(i)=0`$. For $`i\notin T`$,
reordering the columns changes the determinant by a sign, so
$`F(i)^2=d(w\otimes w)(T\cup\lbrace i\rbrace)`$. Thus
$`(D_r d(w\otimes w))(T)=0`$.

The prescribed disjoint pairs give pairwise isotropic vectors, and
$`\mathrm{SO}(n)`$ preserves the complex bilinear form
$`(v,v')\mapsto\sum_i v(i)v'(i)`$. The first assertion therefore gives
$`d(L)\subseteq\ker D_r`$. The compact orbit calculation supplies every
two-row polytabloid in $`d(L^M)`$. Those polytabloids span $`\ker D_r`$.
This proves the equality. If $`2r<n`$, the sign-invariant coefficients
are supported only on equal pairs of subsets, so $`d`$ is injective on
$`L^M`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ExteriorTensorOrbitDeletion.lean#L259) includes supplementary proofs for this entry.
