---
id: unitary_shimura.exterior_tensor_orbit_middle
title: Complementary coordinates in middle degree
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_sign_invariants
- unitary_shimura.exterior_tensor_compact_orbit
- unitary_shimura.exterior_tensor_orbit_deletion
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitMiddle
  declarations:
  - Langlands.RealCoveringGroups.compactExteriorTensorOrbit_middle_coordinate_relation
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_injOn_middle_compactOrbitInvariants
verification:
  alignment: pending
---

# Complementary coordinates in middle degree

Let $`n=2r`$, and let $`e_a`$ denote the $`a`$th coordinate vector of
$`\mathbb C^n`$. Choose pairwise distinct indices $`a_i,b_i`$ for
$`1\leq i\leq r`$, and let $`c_i^2=-1`$. Put
$`v_i=e_{a_i}+c_i e_{b_i}`$, $`u_i=e_{a_i}-c_i e_{b_i}`$, and
$`w=v_1\wedge\cdots\wedge v_r`$. Let $`L`$ be the span of the
$`\mathrm{SO}(n)`$-orbit of $`w\otimes w`$, and let $`M`$ be the
subgroup of determinant-one diagonal sign matrices.

**Proposition.** For every $`r`$-element subset $`S`$, the coefficient
of $`e_S\otimes e_{S^c}`$ on $`L`$ is a fixed scalar multiple of the
coefficient of $`e_S\otimes e_S`$. Consequently the diagonal
projection is injective on $`L^M`$.

**Proof.** Fix an ordering of the coordinates. For any two $`r`$-tuples
$`v,z`$, let $`F(v,z)`$ have rows $`v_1,\ldots,v_r,z_1,\ldots,z_r`$
in that order. For the complex bilinear dot product one has
$`v_i\cdot v_j=0`$ and $`v_i\cdot u_j=2\delta_{ij}`$. After interchanging
the two blocks of columns, the matrix $`F(v,z)F(v,u)^{\mathsf T}`$
is block lower triangular with diagonal blocks $`2I`$ and
$`(z_i\cdot v_j)_{i,j}`$. In particular, taking $`z=u`$ shows that
$`\det F(v,u)\ne0`$.

Take $`z`$ to be the coordinate frame on $`S`$ in increasing order.
Then $`\det(z_i\cdot v_j)`$ is the coefficient $`w_S`$ of $`e_S`$ in $`w`$.
Order the columns of $`F(v,z)`$ by placing $`S^c`$ in increasing order
before $`S`$ in increasing order. The resulting matrix is block upper
triangular with lower diagonal block $`I`$ and upper diagonal block the
matrix of the $`v_i`$ on $`S^c`$. If $`\epsilon_0`$ is the sign of the
block interchange and $`\epsilon_S`$ the sign of this coordinate
reordering, the two determinant identities give

$$
\epsilon_0\det F(v,u)\thinspace w_{S^c}=\epsilon_S 2^r w_S.
$$

The determinant of $`F(v,u)`$ and all the dot products used above are
unchanged when $`v`$ and $`u`$ are translated by a special orthogonal
matrix. Multiplying the displayed identity by $`w_S`$ thus gives the
same relation between tensor coefficients on every orbit vector.
It extends by linearity to $`L`$. For an $`M`$-fixed tensor, only
equal or complementary pairs of subset indices can contribute.
The relation therefore makes the diagonal projection injective
on $`L^M`$. $`\square`$
