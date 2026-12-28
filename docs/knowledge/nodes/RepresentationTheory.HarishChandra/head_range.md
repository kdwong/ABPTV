---
id: harish_chandra.head_range
title: Identification of the head with the range of an intertwiner
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.radical_extremal
- harish_chandra.simple_image
- harish_chandra.maximal_submodule
- harish_chandra.serre
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HeadRange
  declarations:
  - Langlands.HarishChandra.GK.harish_chandra_head
  - Langlands.HarishChandra.GK.head_range
  - Langlands.HarishChandra.GK.head_socle
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Identification of the head with the range of an intertwiner

**Proposition.** Let $X,Y$ be algebraic pair modules. If $X$ is
Harish-Chandra, so is its head. Suppose $T:X\to Y$ has kernel the
greatest proper submodule of $X$. Then $\operatorname{hd}X$ is
irreducible and there is a unique isomorphism
$u:\operatorname{hd}X\to\operatorname{im}T$ satisfying
$u\circ q=T$ with codomain restricted to the image, where $q$
is the canonical projection. If the image is the least nonzero
submodule of $Y$, this is the unique isomorphism
$\operatorname{hd}X\to\operatorname{soc}Y$ inducing $T$.

**Proof.** Closure under quotients gives the first assertion.
The kernel of $q$ is the radical, hence is $\ker T$ by the
extremal submodule lemma. This submodule is maximal proper,
so the quotient is irreducible. The equality of kernels gives
an isomorphism to the image, unique by surjectivity of $q$.
In the last case $\operatorname{im}T=\operatorname{soc}Y$ by
the same lemma. $\square$
