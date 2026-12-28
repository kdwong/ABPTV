---
id: harish_chandra.central_positive
title: Positive eigenspaces under a projection with central kernel
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.central_part
- harish_chandra.positive_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralPositive
  declarations:
  - Langlands.HarishChandra.IsCentralSplitting.positive_section
  - Langlands.HarishChandra.IsCentralSplitting.positive_lift
  - Langlands.HarishChandra.IsCentralSplitting.compact_section
---

# Positive eigenspaces under a projection with central kernel

**Proposition.** Let $`r:\mathfrak g_1\to\mathfrak g`$ and
$`j:\mathfrak g\to\mathfrak g_1`$ define a split central extension of
pairs. For $`b\in\mathfrak g_1`$, let $`\mathfrak n(b)`$ denote the
sum of the positive real eigenspaces of $`\mathrm{ad}\thinspace b`$.
Then $`jrX=X`$ for every $`X\in\mathfrak n(b)`$, and
$`j(\mathfrak n(rb))\subseteq\mathfrak n(b)`$.
In particular $`r`$ induces a linear isomorphism between the two
positive subspaces with inverse induced by $`j`$. The section
also carries the compact Lie algebra into the compact Lie algebra
of the extension.

**Proof.** The projection $`1-jr`$ kills all brackets. It therefore
kills each eigenvector of $`\mathrm{ad}\thinspace b`$ of nonzero weight.
Since $`b-jrb`$ is central, $`\mathrm{ad}\thinspace b`$ and
$`\mathrm{ad}(jrb)`$ coincide. Thus $`j`$ carries positive
eigenvectors to positive eigenvectors or zero. The reverse
inclusion under $`r`$ follows by functoriality. The assertion for
the compact Lie algebras follows from the identification of
the compact groups and the section identity on their differentials.
$`\square`$
