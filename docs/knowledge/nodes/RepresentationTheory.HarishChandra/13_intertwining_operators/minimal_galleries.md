---
id: unitary_shimura.minimal_galleries
title: Existence of minimal galleries for a fixed Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.parabolic_strings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalGalleries
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.previous_chamber
  - Langlands.RealCoveringGroups.StandardIntegral.minimal_gallery
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence of minimal galleries for a fixed Levi

**Definition.** Let $`A`$ be a real vector space. Choose one form
$`\alpha_i\in A^*`$ for each of finitely many distinct hyperplanes.
Fix $`p\in A`$ with $`\alpha_i(p)=1`$ for all $`i`$.
A point $`x`$ is regular if each $`\alpha_i(x)\ne0`$. The chamber of $`x`$
is determined by $`S(x)=\lbrace i:\alpha_i(x)<0\rbrace`$. Index the chambers by
their distinct sets of signs. Two chambers are adjacent when their
sets differ by one index.

**Lemma.** For any regular $`x`$ with $`S(x)\ne\varnothing`$ there is a
regular $`y`$ with $`S(y)=S(x)\setminus\lbrace i\rbrace`$ for some $`i\in S(x)`$.

**Proof.** Choose $`z`$ outside the kernels of all differences
$`\alpha_i-\alpha_j`$ with $`i\ne j`$. Such a point exists because a real
vector space is not a finite union of proper subspaces. Replace $`x`$
by $`x+\epsilon z`$ for sufficiently small positive $`\epsilon`$. The signs
are unchanged and all values are distinct. Choose $`i`$ with
$`\alpha_i(x)`$ the largest negative value. Then
$`y=x+(-\alpha_i(x)+t)p`$ for sufficiently small $`t>0`$ has the required
signs. $`\square`$

**Theorem.** For every chamber $`Q`$ there is a gallery from the chamber
of $`p`$ to $`Q`$ of length equal to the number of separating hyperplanes.
At every step exactly one new hyperplane separates the current chamber
from the initial chamber.

**Proof.** Induct on the number of negative signs, applying the lemma
and adjoining the last step. Every gallery with adjacent steps has
length at least the number of separating hyperplanes, since a change
of each of their signs is necessary. $`\square`$

**Remark.** For parabolics with common Levi the hyperplanes are those
of the restricted roots on the split center of that Levi. Proportional
roots give a single wall. The proof needs only a finite arrangement
and applies to the [[node:unitary_shimura.parabolic_strings|minimal
strings]] without any transitivity hypothesis on a Weyl group.
