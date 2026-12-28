---
id: harish_chandra.twisted_killing_sign
title: Positivity of the twisted Killing form on the underlying real space
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_killing_sign
- harish_chandra.noncompact_killing_sign
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.TwistedKillingSign
  declarations:
  - Langlands.HarishChandra.Jacquet.twisted_real_sign
  - Langlands.HarishChandra.Jacquet.twisted_complex_sign
---

# Positivity of the twisted Killing form on the underlying real space

**Lemma.** Let $`\sigma`$ be a real structure on the complex Lie algebra $`\mathfrak g`$ and let $`\theta`$ be a commuting complex linear Lie algebra involution. Suppose that the real part of the Killing form is nonpositive on the $`+1`$ eigenspace of $`\theta`$ in $`\mathfrak g^\sigma`$ and nonnegative on the $`-1`$ eigenspace in $`\mathfrak g^\sigma`$. For all $`X\in\mathfrak g`$,

$$
 -\mathrm{Re}\kappa(X,\theta\sigma X)\geq 0 .
$$

**Proof.** For $`X\in\mathfrak g^\sigma`$ apply the two signs to $`X+\theta X`$ and $`X-\theta X`$. Subtraction gives $`4\mathrm{Re}\kappa(X,\theta X)\leq 0`$. In general apply this inequality to $`X+\sigma X`$ and $`i(X-\sigma X)`$. Add the two inequalities and use $`\kappa(U,\theta V)=\kappa(V,\theta U)`$, which follows from symmetry and invariance under $`\theta`$. The result is $`4\mathrm{Re}\kappa(X,\theta\sigma X)\leq 0`$. $`\square`$
