---
id: harish_chandra.ideal_killing
title: The Killing form on an embedded Lie ideal
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.cartan_killing_lengths
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.IdealKilling
  declarations:
  - Langlands.HarishChandra.Jacquet.ideal_killing
---

# The Killing form on an embedded Lie ideal

**Lemma.** Let $`j:\mathfrak s\to\mathfrak g`$ be an injective
homomorphism of finite-dimensional complex Lie algebras.
Suppose every element of $`\mathfrak g`$ belongs to the sum of
$`j\mathfrak s`$ and its centralizer. Then
$`\kappa_{\mathfrak g}(jX,jY)=\kappa_{\mathfrak s}(X,Y)`$ for
all $`X,Y\in\mathfrak s`$.

**Proof.** Fix a linear left inverse $`p`$ to $`j`$ and put
$`A=\mathrm{ad}(jX)\mathrm{ad}(jY)`$. The sum
hypothesis implies that $`A`$ takes values in $`j\mathfrak s`$,
so $`jpA=A`$. The trace identity for rectangular compositions
gives

$$
 \mathrm{tr}_{\mathfrak g} A
 =\mathrm{tr}_{\mathfrak s} pAj
 =\mathrm{tr}_{\mathfrak s}
   \mathrm{ad}(X)\mathrm{ad}(Y).
$$

This proves the lemma. $`\square`$
