---
id: harish_chandra.standard_finiteness
title: Finite generation from a greatest proper submodule
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_actions
- harish_chandra.simple_image
- harish_chandra.serre
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardFiniteness
  declarations:
  - Langlands.HarishChandra.finite_generation_of_greatest
  - Langlands.HarishChandra.harish_chandra_of_greatest
  - Langlands.HarishChandra.harish_chandra_range
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Finite generation from a greatest proper submodule

**Proposition.** Suppose an algebraic $`(\mathfrak g,K)`$-module $`X`$ has a
greatest proper submodule $`N`$. Then $`X`$ is finitely generated over
$`U(\mathfrak g)`$. If $`X`$ is also admissible it is a Harish-Chandra module.

**Proof.** Choose $`v\notin N`$ and a finite-dimensional $`K`$-stable subspace
$`U`$ containing $`v`$. The subspace $`U(\mathfrak g)U`$ is $`\mathfrak g`$-stable
by construction and $`K`$-stable by covariance of the enveloping algebra
action. It is not contained in $`N`$ and hence equals $`X`$. A basis of $`U`$
generates $`X`$. The second assertion follows by definition. $`\square`$

**Corollary.** Let $`T\colon X\to Y`$ be an intertwiner with greatest proper
kernel and suppose $`X`$ is admissible. Then the image, with its inherited
pair actions, is a Harish-Chandra module.

**Proof.** The image is a quotient of the Harish-Chandra module $`X`$ and
therefore belongs to the [[node:harish_chandra.serre|Serre subcategory]]
of Harish-Chandra modules. Equivalently, the images of a finite set of
generators generate the image, and complete reducibility of the compact
action bounds the multiplicities by those of the source. $`\square`$
