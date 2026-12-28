---
id: harish_chandra.resolvent_relative
title: A relative ordinary exponent in the contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_control
- harish_chandra.resolvent_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventRelative
  declarations:
  - Langlands.HarishChandra.Jacquet.resolvent_relative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A relative ordinary exponent in the contragredient

Let $`Y`$ be a complex vector space with a linear map $`j:Y\to V^*`$, and let $`U\subset Y`$ be a subspace. Let $`A,p,(B_i),(\alpha_i)`$ be as in the graph seminorm lemma. Suppose the graph seminorm $`P`$ satisfies the growth hypothesis of the resolvent density theorem. Suppose $`q`$ is a nonzero $`P`$-bounded form with $`qA=0`$ and $`j(U)`$ approximates $`q`$ in the sense of the separation proposition. Suppose every form in $`j(U)`$ is $`p`$-bounded.

**Theorem.** Suppose $`C,T_s\in\mathrm{End}(Y)`$ and

$$
 j(Cy-\chi y)=j(y) A,\qquad j(T_s y)=-j(y)B_{i(s)}
$$

for all $`y\in U`$, where $`\alpha_{i(s)}>0`$. There exists a linear form $`f`$ on $`Y`$, nonzero on $`U`$, such that $`f(Cy)=\chi f(y)`$ and $`f(T_s y)=0`$ on $`U`$.

**Proof.** Take the inverse image under $`j`$ of the subspace of forms satisfying the uniform resolvent estimate. By separation it does not contain $`U`$. By the estimates on transpose images it contains $`(C-\chi)U`$ and all $`T_sU`$. Separate a vector in $`U`$ from this subspace by an algebraic linear form. $`\square`$
