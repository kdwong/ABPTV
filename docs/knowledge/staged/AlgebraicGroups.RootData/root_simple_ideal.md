---
id: root_data.root_simple_ideal
title: The unique original simple ideal supporting a root
kind: theorem
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.ideal_cartan_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.RootSimpleIdeal
  declarations:
    - Langlands.RootData.exists_unique_atomic_ideal_rootSpace_le
verification: {}
---

# The unique original simple ideal supporting a root

Let $`F`$ be a field of characteristic zero, $`\mathfrak d`$ a
finite-dimensional semisimple $`F`$-Lie algebra with nondegenerate Killing
form, and $`\mathfrak a`$ a splitting Cartan.

**Theorem.** For every root $`\alpha`$, exactly one minimal nonzero ideal
$`I`$ of $`\mathfrak d`$ contains $`\mathfrak d_\alpha`$.

**Proof.** Choose $`0\ne X\in\mathfrak d_\alpha`$. For an original
simple ideal $`I`$, decompose $`\mathfrak d=I\oplus I^c`$ and write
$`X=X_I+X_{I^c}`$. The projection onto $`I`$ commutes with every adjoint
action, since both summands are ideals and commute. Hence $`X_I`$ belongs
to the same original root space. If $`X_I\ne0`$, one-dimensionality gives
$`\mathfrak d_\alpha=F X_I\subseteq I`$.

Suppose every $`X_I`$ vanishes. Then $`X\in I^c`$ for every simple
ideal $`I`$, so $`[I,X]=0`$ for every such $`I`$. These ideals span
$`\mathfrak d`$; therefore $`[\mathfrak d,X]=0`$. This contradicts
$`[H,X]=\alpha(H)X`$ for an $`H`$ with $`\alpha(H)\ne0`$.
Existence follows. Distinct minimal nonzero ideals are disjoint, whereas
the root space is nonzero; this proves uniqueness. $`\square`$
