---
id: root_data.classified_root_lengths
title: Root lengths and the G2 distinction from Cartan type
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.irreducible_root_system_classification
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths
  declarations:
    - Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
    - Langlands.RootData.maximal_rootLength_of_hasCartanType_isSimplyLaced
    - Langlands.RootData.hasCartanType_G2_iff
    - Langlands.RootData.isNotG2_of_hasCartanType_ne_G2
verification: {}
---

# Root lengths and the G2 distinction from Cartan type

Let $`P`$ be a finite irreducible reduced crystallographic real root
system, let $`\Delta`$ be a base of valid Cartan type $`t`$, and let
$`B`$ be an invariant positive root form. Write
$`\ell(\alpha)=B(\alpha,\alpha)`$.

**Proposition.** If $`t`$ is simply laced, then
$`\ell(\alpha)=\ell(\beta)`$ for every pair of roots.
Moreover, the Cartan type is $`G_2`$ if and only if there are roots
$`\alpha,\beta`$ with $`\langle\alpha,\beta^\vee\rangle=-3`$.
Every other valid Cartan type has all Cartan integers in
$`\lbrace-2,-1,0,1,2\rbrace`$.

**Proof.** For simple roots $`\alpha_i,\alpha_j`$, invariance gives

$$
a_{ij}\ell(\alpha_j)=a_{ji}\ell(\alpha_i).
$$

In a simply laced type the Cartan matrix is symmetric. Adjacent vertices
have nonzero Cartan entry, so adjacent simple roots have equal lengths.
The base diagram is connected by irreducibility. Equality propagates
along every path, and all simple roots consequently have equal lengths.
Every root is Weyl-conjugate to a simple root, so all roots have equal
lengths.

The rank-two characterization of $`G_2`$ identifies its Cartan type
with the existence of a Cartan integer $`-3`$. Uniqueness of the valid
Cartan type therefore excludes this integer in every other type.
The crystallographic reduced root-string bounds then give the five
remaining possible Cartan integers. $`\square`$
