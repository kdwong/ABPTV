---
id: root_data.canonical_coordinate_root_form
title: Canonical forms in standard root coordinates
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.standard_coordinate_root_sets
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.CanonicalCoordinateRootForm
  declarations:
    - Langlands.RootData.exists_equal_orthogonal_coordinates_of_rootSetB
    - Langlands.RootData.exists_equal_orthogonal_coordinates_of_rootSetC
    - Langlands.RootData.exists_equal_orthogonal_coordinates_of_rootSetF4
    - Langlands.RootData.exists_canonical_equal_orthogonal_coordinates_of_rootSetB
    - Langlands.RootData.exists_canonical_equal_orthogonal_coordinates_of_rootSetC
    - Langlands.RootData.exists_canonical_equal_orthogonal_coordinates_of_rootSetF4
verification: {}
---

# Canonical forms in standard root coordinates

Let $`P`$ be a finite real root system on a real vector space $`V`$.
Let $`B`$ be an invariant symmetric bilinear form, positive on every
root. Let $`(e_i)`$ be a basis of $`V`$, indexed by a nonempty finite
set. Suppose that the original root set is the standard coordinate root
set of type $`B`$, $`C`$, or $`F_4`$ in this basis.

**Proposition.** There exists $`c>0`$ such that

$$
B(e_i,e_j)=c\thinspace\delta_{ij}\qquad\text{for all }i,j.
$$

In particular, this assertion applies to the original canonical root form.

**Proof.** Each independent coordinate sign change and each coordinate
permutation preserves each of the three stated root sets. A reflection in
a given root preserving a finite spanning root set is unique. The reflection
in the coordinate axis is therefore the sign change on that coordinate;
the axis root is $`e_i`$ in types $`B`$ and $`F_4`$, and $`2e_i`$
in type $`C`$. Invariance under these reflections gives
$`B(e_i,e_j)=0`$ for $`i\ne j`$. For $`i\ne j`$, the vector
$`e_i-e_j`$ is a root in all three types, and its reflection interchanges
$`e_i,e_j`$. Hence $`B(e_i,e_i)=B(e_j,e_j)`$. Positivity on an axis
root makes the common value positive. $`\square`$
