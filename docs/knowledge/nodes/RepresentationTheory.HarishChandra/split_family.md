---
id: harish_chandra.split_family
title: Split families of inducing characters
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
- harish_chandra.grading_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.SplitFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.IsSplitFamily
  - Langlands.HarishChandra.Parabolic.gradingTwist
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Split families of inducing characters

**Definition.** Let $`e`$ embed the Levi pair in the ambient pair.
A complex linear family $`A:\Omega\to\mathfrak m`$ of split directions
will mean that each $`A(z)`$ is central in $`\mathfrak m`$, is fixed by
the compact Levi, and satisfies
$`\kappa_{\mathfrak g}(e A(z),\mathfrak k)=0`$. Given a Lie character
$`\nu_0`$ of $`\mathfrak m`$, put

$$
 \nu_z(X)=\nu_0(X)+\kappa_{\mathfrak g}(e A(z),e X).
$$

This defines a Lie character, since invariance of the Killing form
and centrality give $`\kappa_{\mathfrak g}(e A(z),e[X,Y])=0`$.
