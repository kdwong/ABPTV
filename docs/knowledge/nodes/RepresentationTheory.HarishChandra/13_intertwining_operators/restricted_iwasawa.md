---
id: unitary_shimura.restricted_iwasawa
title: Iwasawa coordinates in a restricted chamber
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan
- unitary_shimura.restricted_extremal
- harish_chandra.iwasawa_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RestrictedIwasawa
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Iwasawa coordinates in a restricted chamber

**Definition.** Fix split Cartan coordinates as above. A choice of
restricted Iwasawa coordinates for sets $`N,\bar N`$ of root vectors
consists of the following data, independent of a point of the
chamber. Write $`\mathfrak n=\mathrm{span}N`$ and
$`H_i=-A(\alpha_i^\vee)`$.

* Every $`U\in N`$ has split weight $`c\alpha`$ for a positive indivisible
  root $`\alpha`$ and $`c>0`$. Choose vectors $`X_j`$ of split weight
  $`-\gamma_j`$ with $`\gamma_j`$ either zero or a positive multiple
  of a positive root. Take $`\bar N=\lbrace X_j:\gamma_j\ne0\rbrace`$.
* The linear compact coordinates $`r_j`$ satisfy $`r_j(X_k)=\delta_{jk}`$,
  are real on the compact translates of real split elements, and give

  $$
  Y\equiv-\sum_i\kappa(D_i,Y)H_i-\sum_j r_j(Y) Z_j
     \pmod{\mathfrak n}
  $$

  for every $`Y\in\mathfrak g`$.
* Take an ordered family $`f_j`$ with split weights $`-c_j\alpha(j)`$ and
  a linear map $`p`$ with $`p(f_j)=e_j`$. The kernel of $`p`$ is stable under
  $`A(x)`$ and $`N`$. The span of the $`f_j`$ is stable under the $`X_k`$.
  The sum of the $`c_j`$ over $`\alpha(j)=\alpha`$ is $`m_\alpha`$ for
  positive roots and zero otherwise, where $`m`$ is Weyl invariant
  and strictly positive on the simple roots.

For the usual choices $`f_j`$ is a root basis of the opposite nilradical,
$`p`$ is projection along the minimal parabolic, $`c_j`$ is one or two,
and $`m_\alpha`$ is the multiplicity of $`\alpha`$ plus twice the multiplicity
of $`2\alpha`$.
