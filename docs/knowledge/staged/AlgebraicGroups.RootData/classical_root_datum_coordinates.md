---
id: root_data.classical_root_datum_coordinates
title: Classical coordinates of the integral B and C root data
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.coordinate_root_datum_base_change
  - root_data.standard_coordinate_root_sets
verification: {}
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.RootData.ClassicalRootDatumCoordinates
  declarations:
  - Langlands.RootData.exists_rootSetB_typeB_coordinateBaseChange
  - Langlands.RootData.exists_based_rootSetB_typeB_coordinateBaseChange
  - Langlands.RootData.exists_rootSetC_typeC_coordinateBaseChange
  - Langlands.RootData.exists_based_rootSetC_typeC_coordinateBaseChange
---

# Classical coordinates of the integral B and C root data

Let $`n`$ be a nonnegative integer. Extend the standard integral root data
of types $`B_n`$ and $`C_n`$ entrywise to the real field. Let $`w_i`$
be the classical coordinate vectors expressed in fundamental weights,
and let $`v_j`$ be their corresponding integral coweights.

**Proposition.** In each case, the real vectors $`w_i`$, for
$`0\leq i<n`$, form a basis. In this basis the roots are exactly

$$
\lbrace\pm e_i\rbrace\cup\lbrace\pm e_i\pm e_j:i\ne j\rbrace
\quad\text{in type }B_n,
$$

and

$$
\lbrace\pm2e_i\rbrace\cup\lbrace\pm e_i\pm e_j:i\ne j\rbrace
\quad\text{in type }C_n.
$$

**Proof.** The integral identities
$`w_i\cdot v_j=2\delta_{ij}`$ in type $`B`$, and
$`w_i\cdot v_j=\delta_{ij}`$ in type $`C`$, remain valid over the real
field. Pairing a linear relation with each $`v_j`$ proves independence.
The cardinality of each family is the dimension, so each is a basis.

In type $`B`$, the existing root enumeration consists of a signed
coordinate vector or the sum of two such vectors on distinct axes.
In type $`C`$, its indices $`(i,j,s)`$ give a signed difference when
$`i<j`$, a signed sum when $`j<i`$, and a signed double when $`i=j`$.
Both descriptions include every sign and every indicated pair of axes.
Entrywise extension preserves these identities. $`\square`$

**Proposition.** In the bases above, the ordered simple roots of each
pinned datum are $`e_i-e_{i+1}`$ for $`1\leq i<n`$. At the last index the
simple root is $`e_n`$ in type $`B_n`$ and $`2e_n`$ in type $`C_n`$. For $`n=0`$
the assertions are vacuous.

**Proof.** The $`i`$-th simple root has the $`i`$-th row of the Cartan
matrix as its coordinates in fundamental weights. For $`j<n`$, the
pairing of $`e_i`$ with the $`j`$-th simple coroot is
$`\delta_{ij}-\delta_{i,j+1}`$. For $`j=n`$, it is $`2\delta_{in}`$ in
type $`B_n`$ and $`\delta_{in}`$ in type $`C_n`$. Taking the indicated
differences gives the Cartan rows before the last index. The last row
equals the coordinates of $`e_n`$ in type $`B_n`$ and those of $`2e_n`$ in
type $`C_n`$. $`\square`$

**Formal proof status.** Lean verifies the four declarations in the
individual module.
