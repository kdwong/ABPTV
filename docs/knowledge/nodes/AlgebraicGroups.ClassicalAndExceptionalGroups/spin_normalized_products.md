---
id: classical_and_exceptional_groups.spin_normalized_products
title: Normalized vector products in the real Spin group
kind: theorem
status: proved
primary_topic: AlgebraicGroups.ClassicalAndExceptionalGroups
topics:
- AlgebraicGroups.ClassicalAndExceptionalGroups
uses:
- classical_and_exceptional_groups.clifford_vector_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizedProducts
  declarations:
  - Langlands.ClassicalAndExceptionalGroups.exists_normalized_vector_product_of_spinGroup
verification:
  alignment: pending
---

# Normalized vector products in the real Spin group

**Proposition.** Every element of the real Spin group is an ordered
product of an even number of Clifford images of vectors of quadratic
value $`1`$ or $`-1`$, with product of the quadratic values equal to $`1`$.

**Proof.** Express the element as a product of nonisotropic vectors. The
grade involution fixes the element, so the product has even length.
Divide each vector $`v`$ by $`\sqrt{|Q(v)|}`$. The original element is
the resulting product multiplied by the product $`c`$ of the positive
square roots. Its reversion norm is $`c^2`$ times the product of the new
quadratic values. Since the reversion norm is one and each new value
is $`1`$ or $`-1`$, their product is $`1`$ and $`c=1`$. $`\square`$
