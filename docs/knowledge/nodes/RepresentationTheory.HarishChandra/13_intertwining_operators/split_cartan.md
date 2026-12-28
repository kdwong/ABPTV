---
id: unitary_shimura.split_cartan
title: Split Cartan coordinates for the restricted Weyl group
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.compact_real_form
- unitary_shimura.weyl_maximum
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Split Cartan coordinates for the restricted Weyl group

**Definition.** Let $`U`$ be the real space of a finite reduced restricted
root system with simple roots $`\alpha_i`$ and Weyl group $`W`$. Write
$`\kappa`$ for the Killing form, $`\mathfrak k`$ for the compact Lie
algebra after complexification and $`L`$ for the compact real form
with tangent directions $`Z_j`$ spanning $`\mathfrak k`$ over $`\mathbb C`$.
The split Cartan coordinates used here consist of the following data.

* One has $`\mathfrak g=\mathfrak k+\mathfrak p`$ with
  $`\kappa(\mathfrak p,\mathfrak k)=0`$, $`[\mathfrak p,\mathfrak p] \subseteq\mathfrak k`$ and $`L`$ preserving $`\mathfrak p`$.
* The subspace $`\mathfrak a\subseteq\mathfrak p`$ is abelian. A real
  linear map $`A:U^*\to\mathfrak a`$ gives the split elements. For
  $`x(\alpha_i)>0`$ for every $`i`$ the centralizer of $`A(x)`$ in
  $`\mathfrak p`$ is contained in $`\mathfrak a`$. A finite family
  of simultaneous weight vectors for $`A`$ spans $`\mathfrak g`$.
* For each $`i`$ one has $`D_i=A(d_i)`$ and a dominant $`\omega_i\in U`$
  such that $`\kappa(D_i,A(x))=x(\omega_i)`$ for all $`x`$.
  All $`\kappa(A(y),\mathrm{Ad}(k^{-1})A(x))`$ are real for
  $`k\in L`$. If $`\mathrm{Ad}(k)`$ preserves $`\mathfrak a`$, some
  $`w\in W`$ satisfies

  $$
  \kappa(D_i,\mathrm{Ad}(k^{-1})A(x))=x(w\omega_i)
  $$

  for every $`i,x`$.

For the application one takes the fundamental weights. The definition
only requires dominance.
