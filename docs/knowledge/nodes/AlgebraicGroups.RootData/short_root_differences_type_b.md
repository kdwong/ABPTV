---
id: root_data.short_root_differences_type_b
title: Short-root differences in standard type B coordinates
kind: proposition
status: proved
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.standard_coordinate_root_sets
  - root_data.root_form_and_positive_definiteness
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.ShortRootDifferences
  declarations:
    - Langlands.RootData.exists_difference_root_of_short_roots_of_rootSetB
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Short-root differences in standard type B coordinates

Let $`P`$ be a finite real crystallographic root pairing with root set
$`R_B(e)`$, where $`(e_i)`$ is a basis and its positive invariant form
satisfies $`B(e_i,e_j)=c\delta_{ij}`$, with $`c>0`$. A root is called
strictly short if some root has larger squared length.

**Proposition.** If $`\alpha,\beta`$ are distinct, nonopposite strictly
short roots, then $`\delta=\alpha-\beta`$ is a root and

$$
\langle\delta,\alpha^\vee\rangle=2,\qquad
\langle\alpha,\delta^\vee\rangle=1.
$$

**Proof.** Every root has squared length $`c`$ or $`2c`$, so a
strictly short root is a signed coordinate vector. Write
$`\alpha=\varepsilon e_i`$ and $`\beta=\eta e_j`$, where the signs
belong to $`\lbrace1,-1\rbrace`$. Distinctness and nonopposition imply
$`i\ne j`$. Hence $`\delta=\varepsilon e_i-\eta e_j`$ belongs to
$`R_B(e)`$. Orthogonality gives

$$
B(\alpha,\alpha)=c,\quad B(\delta,\delta)=2c,\quad
B(\delta,\alpha)=B(\alpha,\delta)=c.
$$

The root-form identity
$`2B(u,v)=\langle u,v^\vee\rangle B(v,v)`$ gives the two asserted
Cartan integers. $`\square`$
