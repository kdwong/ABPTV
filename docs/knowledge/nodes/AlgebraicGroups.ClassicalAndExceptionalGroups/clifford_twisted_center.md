---
id: classical_and_exceptional_groups.clifford_twisted_center
title: The scalar kernel of twisted Clifford conjugation
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.CliffordTwistedCenter
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.exists_scalar_of_clifford_twisted_commutes
  - Langlands.ClassicalAndExceptionalGroups.exists_scalar_of_clifford_twisted_commutes_over_field
verification:
  alignment: pending
---

# The scalar kernel of twisted Clifford conjugation

**Proposition.** Let $`V`$ be a finite-dimensional vector space over a
field of characteristic zero with
nondegenerate quadratic form $`Q`$. Write $`\iota`$ for its vector inclusion
in $`\mathrm{Cl}(Q)`$ and $`\gamma`$ for the grade involution. If
$`x\in\mathrm{Cl}(Q)`$ satisfies $`\iota(v)x=\gamma(x)\iota(v)`$ for
every $`v\in V`$, then $`x`$ is scalar.

**Proof.** Write $`B`$ for the bilinear form associated with $`Q`$. For
$`\lambda\in V^*`$, let $`D_\lambda`$ denote left contraction, characterized
by $`D_\lambda(1)=0`$ and
$`D_\lambda(\iota(w)y)=\lambda(w)y-\iota(w)D_\lambda(y)`$.
The Clifford relations and induction on products of vectors give

$$
\iota(v)y-\gamma(y)\iota(v)=2D_{B(v,-)}(y).
$$

Nondegeneracy gives $`D_\lambda(x)=0`$ for all $`\lambda\in V^*`$. The
linear equivalence from the Clifford algebra to the exterior algebra
preserves contraction and scalars.

Choose a basis $`(v_i)`$ of $`V`$ with dual basis $`(\lambda_i)`$. In the
exterior algebra let $`L_i`$ be left exterior multiplication by $`v_i`$ and
put $`P_i=1-L_iD_{\lambda_i}`$. The contraction identity gives $`P_iL_i=0`$
and $`P_iL_j=L_jP_i`$ for $`j\ne i`$. The composition of all the $`P_i`$
therefore kills every product of positive degree and fixes scalars.
It also fixes the image of $`x`$, since each contraction vanishes there.
Hence the image of $`x`$, and thus $`x`$, is scalar. $`\square`$
