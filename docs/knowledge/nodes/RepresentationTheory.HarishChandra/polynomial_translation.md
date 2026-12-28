---
id: harish_chandra.polynomial_translation
title: Translation on the algebraic dual of the polynomial ring
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_filtration
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.PolynomialTranslation
  declarations:
  - Langlands.HarishChandra.Osborne.translate
  - Langlands.HarishChandra.Osborne.translate_apply
  - Langlands.HarishChandra.Osborne.translate_no_eigenvector
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Translation on the algebraic dual of the polynomial ring

For $`f\in\mathbb C[X]^*`$ put $`(Tf)(p)=f(p(X+1))`$.

**Lemma.** If $`Tf=cf`$ for a complex number $`c`$, then $`f=0`$.

**Proof.** Suppose $`d`$ is the least degree with $`f(X^d)\ne0`$.
Evaluation on $`X^d`$ gives $`c=1`$. Evaluation on $`X^{d+1}`$
then gives $`(d+1)f(X^d)=0`$ by the binomial formula, a
contradiction. $`\square`$
