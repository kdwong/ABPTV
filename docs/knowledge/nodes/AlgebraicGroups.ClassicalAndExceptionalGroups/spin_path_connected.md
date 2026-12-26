---
id: classical_and_exceptional_groups.spin_path_connected
title: Path connectedness of the split Spin group
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.spin_normalized_products
- classical_and_exceptional_groups.split_unit_quadrics
- classical_and_exceptional_groups.spin_vector_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinPathConnected
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.pathConnectedSpace_spinGroup_of_unit_quadrics
  - Langlands.ClassicalAndExceptionalGroups.pathConnectedSpace_split_spinGroup
verification:
  alignment: pending
---

# Path connectedness of the split Spin group

**Proposition.** Let $`Q`$ be a quadratic form on a finite-dimensional
real vector space. Suppose its level sets $`Q=1`$ and $`Q=-1`$ are path
connected and contain an orthogonal pair $`a,b`$ of respective values
$`1,-1`$. Then the real Spin group is path connected in the induced
Clifford topology. In particular, this holds for the signed diagonal
form when each sign occurs at least twice.

**Proof.** For a fixed sequence of quadratic values in $`\lbrace1,-1\rbrace`$,
the set of corresponding Clifford products is path connected. It is
the image under multiplication and the Clifford inclusion of the
product of the indicated unit quadrics. For an even sequence with
product of values one, the set of Clifford products lies in Spin.

Express a Spin element by such a sequence. In the same set of products,
replace each factor of value $`1`$ by $`a`$ and each factor of value $`-1`$
by $`b`$. Set $`P=\iota(a)`$ and $`N=\iota(b)`$. Then $`P^2=1`$, $`N^2=-1`$,
and $`NP=-PN`$. A product of pairs of these generators is $`\pm1`$ if
the product of the quadratic values is $`1`$, and $`\pm PN`$ if it is
$`-1`$, since $`(PN)^2=1`$. Thus the original element is joined in Spin
to $`1`$ or $`-1`$. The products $`\iota(v)\iota(a)`$ with $`Q(v)=1`$ give a
path-connected subset containing both $`1`$ and $`-1`$.

For the signed diagonal form, coordinate vectors provide the reference
pair and the two unit quadrics are path connected. $`\square`$
