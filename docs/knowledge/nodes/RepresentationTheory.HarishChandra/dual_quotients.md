---
id: harish_chandra.dual_quotients
title: Excluding common quotients by finite duality
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.monoform
- harish_chandra.dual_separation
- harish_chandra.compact_lift
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualQuotients
  declarations:
  - Langlands.HarishChandra.no_common_quotient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Excluding common quotients by finite duality

**Theorem.** Let $`V`$ be an algebraic $`(\mathfrak g,K)`$-module
whose finite contragredient $`D`$ is [[node:harish_chandra.monoform|monoform]].
For each proper submodule $`C\subset V`$ there cannot be surjections
$`q:V\to W`$ and $`b:C\to W`$ onto the same nonzero module $`W`$.

**Proof.** Suppose both surjections exist. Form the relation

$$
 R=\lbrace(f,g)\in D\oplus D\mid f(v)=g(w)
          \text{ whenever }v\in C,\space w\in V,\space bv=qw\rbrace.
$$

It is stable under the diagonal contragredient actions by equivariance.
Surjectivity of $`b`$ gives uniqueness of the second coordinate. There
is a nonzero $`f`$ with $`(f,0)\in R`$, since the finite dual separates
$`C`$ from vectors outside $`C`$. The graph criterion gives $`g=0`$
for every pair in $`R`$.

Choose $`g\ne0`$ in the annihilator of $`\ker q`$. Complete reducibility
on $`K`$ gives a retraction $`r:V\to C`$ and a compact equivariant lift
$`A:V\to V`$ of $`br`$ through $`q`$. The pullback $`gA`$ is $`K`$-finite
and $`(gA,g)\in R`$, a contradiction. In this argument the group
action on a surjective image is the induced compact action, even if
the initial notation for $`W`$ only specifies operators on the joint
generators. $`\square`$
