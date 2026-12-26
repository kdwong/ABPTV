---
id: root_data.ideal_cartan_roots
title: Original Cartan roots and coroots under ideal inclusion
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - unitary_shimura.cartan_ideal_decomposition
  - root_data.lie_root_system
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.IdealCartanRoots
  declarations:
    - Langlands.RootData.exists_rootEmbedding_of_complementary_ideal
verification: {}
---

# Original Cartan roots and coroots under ideal inclusion

Let $`F`$ be a field of characteristic zero. Let $`L`$ be a
finite-dimensional semisimple Lie algebra over $`F`$, let
$`L=I\oplus J`$ be a sum of complementary ideals, and let
$`\mathfrak h`$ be a split Cartan subalgebra. Put
$`\mathfrak h_I=\mathfrak h\cap I`$. Assume that the Killing forms
of $`L`$ and $`I`$ are nondegenerate.

**Proposition.** The original direct-sum projection induces a linear map
$`\pi_I:\mathfrak h\to\mathfrak h_I`$ whose restriction to
$`\mathfrak h_I`$ is the identity. For every root $`\alpha`$ of
$`(I,\mathfrak h_I)`$, the functional
$`\bar\alpha=\alpha\circ\pi_I`$ is a root of
$`(L,\mathfrak h)`$. The map $`\alpha\mapsto\bar\alpha`$ is injective,
and the original inclusion $`I\hookrightarrow L`$ satisfies

$$
I_\alpha=L_{\bar\alpha},\qquad
\alpha^\vee=\bar\alpha^\vee.
$$

Here the first equality identifies $`I_\alpha`$ with its image in $`L`$,
and the second uses the same inclusion on the coroot.

**Proof.** The prescribed Cartan decomposes as
$`\mathfrak h_I\oplus\mathfrak h_J`$. Thus the original ideal
projection restricts to the stated Cartan projection. Distinct ideals
$`I,J`$ commute. The bracket eigenvalue equations on $`I`$ therefore
extend from $`\mathfrak h_I`$ to $`\mathfrak h`$ by zero on
$`\mathfrak h_J`$. A nonzero root vector proves that $`\bar\alpha`$
is an ambient root. Restriction to $`\mathfrak h_I`$ proves injectivity.

The inclusion of root spaces just proved is an equality because both
root spaces are one-dimensional. Choose an $`\mathfrak{sl}_2`$-triple
in $`I`$ with positive and negative vectors in the two opposite root
spaces. Its image is the same triple in $`L`$. In each algebra the
semisimple member of this triple is the canonical coroot. The coroots
therefore agree under the original inclusion. $`\square`$
