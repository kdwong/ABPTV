---
id: harish_chandra.bracket_evaluation
title: The Lie bracket in the compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.BracketEvaluation
  declarations:
  - Langlands.HarishChandra.bracket_of_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Lie bracket in the compact realization

**Proposition.** Let $`(\mathfrak g,K)`$ be an algebraic Harish-Chandra
pair, $`j\colon\mathfrak p\to\mathfrak g`$ a Lie homomorphism and
$`\mathfrak g=j\mathfrak p+\mathfrak k`$, where $`\mathfrak k`$ denotes
the embedded Lie algebra of $`K`$. Let $`(V,\rho)`$ be a rational $`K`$-module
and $`(E,d)`$ a $`\mathfrak p`$-module. Suppose $`q\colon V\to E`$ is linear
and $`\bigcap_{k\in K}\ker(q\rho(k))=0`$. Suppose
$`L\colon\mathfrak g\to\mathrm{End}(V)`$ is $`K`$-equivariant,
$`L|_{\mathfrak k}=d\rho`$, and $`qL(jU)=d(U)q`$ for all $`U\in\mathfrak p`$.
Then $`L([A,B])=[L(A),L(B)]`$ for all $`A,B\in\mathfrak g`$.

**Proof.** Whenever one argument lies in $`\mathfrak k`$, this is
[[node:harish_chandra.compact_differential|differentiated covariance]]
and skew symmetry. On a pair $`jU,jW`$, applying $`q`$ gives the desired
identity by the bracket relation for $`d`$. Bilinearity and the sum
decomposition of $`\mathfrak g`$ give
$`q(L([A,B])-[L(A),L(B)])=0`$ for all $`A,B`$. Apply this to
$`\mathrm{Ad}(k)A,\mathrm{Ad}(k)B`$ and $`\rho(k)v`$.
Covariance shows that $`q\rho(k)`$ annihilates the difference acting on
$`v`$ for every $`k`$. Separation completes the proof. $`\square`$
