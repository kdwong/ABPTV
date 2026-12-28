---
id: classical_and_exceptional_groups.type_b_matrix_root_system
title: Roots of the diagonal splitting Cartan in the odd orthogonal Lie algebra
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.type_b_matrix_cartan
- root_data.recognize_type_b_root_set
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixRootSystem
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.range_root_typeBDiagonalCartan
  - Langlands.ClassicalAndExceptionalGroups.exists_hasCartanType_typeBDiagonalCartan
verification:
  alignment: pending
---

# Roots of the diagonal splitting Cartan in the odd orthogonal Lie algebra

**Proposition.** Let $`r\geq1`$ and let $`\mathfrak g`$ be the split odd
orthogonal matrix Lie algebra of rank $`r`$, realized as in the
[[node:classical_and_exceptional_groups.type_b_matrix_cartan|diagonal Cartan proposition]].
Assume that the Killing form of $`\mathfrak g`$ is nondegenerate. Let $`e_i`$
denote the linear form $`H\mapsto h_i`$ on the diagonal Cartan, where
$`H`$ has entries $`0,h_i,-h_i`$. Its roots are

$$
\lbrace\pm e_i:1\leq i\leq r\rbrace\space\cup+\lbrace\pm e_i\pm e_j:1\leq i<j\leq r\rbrace.
$$

In particular its root system has Cartan type $`B_r`$.

**Proof.** For each basis index $`p`$, write $`d_p`$ for its diagonal linear
form and $`p^*`$ for its opposite. If a root vector $`X`$ has a nonzero entry
$`X_{pq}`$, its eigenvalue under the bracket with a diagonal matrix is
$`d_p-d_q`$. Since the root is nonzero, $`p\ne q`$. The skew-adjoint equation
forces $`X_{pq}=0`$ when $`p=q^*`$, so $`p\ne q^*`$ as well.
Conversely, for every such pair $`(p,q)`$ the skew-adjoint matrix
$`E_{pq}-(s_p/s_q)E_{q^*p^*}`$ has entry $`1`$ at $`(p,q)`$ and weight
$`d_p-d_q`$. The diagonal linear forms are $`0,e_i,-e_i`$. Their differences
for the indicated pairs are exactly the displayed set. The
[[node:root_data.recognize_type_b_root_set|recognition by coordinate roots]]
then supplies a base of Cartan type $`B_r`$. $`\square`$
