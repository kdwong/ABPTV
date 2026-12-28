---
id: harish_chandra.finite_power
title: Finite generation for a single element of a nilradical power
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_submodule
- harish_chandra.jacquet_power
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FinitePower
  declarations:
  - Langlands.HarishChandra.Jacquet.finite_power
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation for a single element of a nilradical power

**Lemma.** Let $`V`$ be an admissible algebraic module and let $`d\ge0`$.
If $`v\in\mathfrak u^dV`$ then $`v\in\mathfrak u^d X`$ for some
Harish-Chandra submodule $`X\subseteq V`$.

**Proof.** Every such vector is a finite sum of products of
$`d`$ Lie operators applied to vectors in $`V`$. This assertion
follows by induction on $`d`$, using the definition of the
powers as sums of images. Take the pair submodule generated
by the finitely many vectors to which those products are
applied. The finite submodule lemma applies. $`\square`$
