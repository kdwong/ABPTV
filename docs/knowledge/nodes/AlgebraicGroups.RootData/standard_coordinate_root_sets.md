---
id: root_data.standard_coordinate_root_sets
title: Standard coordinate root sets of types B, C, D, and F4
kind: definition
status: formalized
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.root_systems
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
  declarations:
    - Langlands.RootData.rootSetB
    - Langlands.RootData.rootSetC
    - Langlands.RootData.rootSetD
    - Langlands.RootData.rootSetF4
    - Langlands.RootData.form_self_le_of_mem_rootSetB
    - Langlands.RootData.form_self_le_of_mem_rootSetC
    - Langlands.RootData.form_self_le_of_mem_rootSetF4
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Standard coordinate root sets of types B, C, D, and F4

Let $`V`$ be a finite-dimensional real vector space with basis
$`(e_i)_{i\in I}`$. Each occurrence of a sign below means a scalar in
$`\lbrace1,-1\rbrace`$, and different signs are chosen independently.

**Definition.** The standard coordinate sets of types $`B`$, $`C`$, and $`D`$
relative to this basis are

$$
R_B(e)=\lbrace\varepsilon e_i\rbrace\cup
\lbrace\varepsilon e_i+\eta e_j:i\ne j\rbrace,
\qquad
R_C(e)=\lbrace2\varepsilon e_i\rbrace\cup
\lbrace\varepsilon e_i+\eta e_j:i\ne j\rbrace,
\qquad
R_D(e)=\lbrace\varepsilon e_i+\eta e_j:i\ne j\rbrace.
$$

When $`I=\lbrace0,1,2,3\rbrace`$, put

$$
R_{F_4}(e)=R_B(e)\cup
\left\lbrace\frac12\sum_{i=0}^3\varepsilon_i e_i\right\rbrace.
$$

These definitions specify sets of vectors. Identification of a given
root system with one of these sets is a separate assertion.

**Lemma.** Let $`B`$ be a real bilinear form such that
$`B(e_i,e_j)=c\delta_{ij}`$, where $`c\geq0`$. Then

$$
B(x,x)\leq2c\quad(x\in R_B(e)),\qquad
B(x,x)\leq4c\quad(x\in R_C(e)),\qquad
B(x,x)\leq2c\quad(x\in R_{F_4}(e)).
$$

**Proof.** A signed coordinate vector has squared length $`c`$, and
a signed sum on two distinct coordinates has squared length $`2c`$.
A vector $`2\varepsilon e_i`$ has squared length $`4c`$. In rank
four, each signed half-sum has squared length
$`\tfrac14\sum_{i=0}^3c=c`$. These formulas prove the inequalities.
$`\square`$
