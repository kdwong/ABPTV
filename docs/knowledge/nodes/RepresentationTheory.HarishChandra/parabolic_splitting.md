---
id: harish_chandra.parabolic_splitting
title: Splittings over a Levi pair and opposite parabolics
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_embedding
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicSplitting
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting
  - Langlands.HarishChandra.Parabolic.Opposite
  - Langlands.HarishChandra.Parabolic.Opposite.symm
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Splittings over a Levi pair and opposite parabolics

**Definition.** Fix a [[node:harish_chandra.pair_embedding|closed
embedding of pairs]] $`(i,b)\colon(\mathfrak l,H)\to(\mathfrak g,K)`$.
A splitting over this embedding consists of a complex Lie algebra
$`\mathfrak p`$, a Lie inclusion $`j\colon\mathfrak p\hookrightarrow \mathfrak g`$, a Lie projection $`r\colon\mathfrak p\to\mathfrak l`$
and a Lie section $`t\colon\mathfrak l\to\mathfrak p`$, with
$`rt=1`$ and $`jt=b`$. Require that $`i(H)`$ preserve $`j\mathfrak p`$ and
act on its Levi quotient by the given action of $`H`$. Write
$`\mathfrak k=\mathrm{Lie}(K)`$ and $`\mathfrak h=\mathrm{Lie}(H)`$.
The compact intersection and sum are required to be

$$
   j\mathfrak p\cap\kappa_K\mathfrak k=b\kappa_H\mathfrak h,\qquad
   j\mathfrak p+\kappa_K\mathfrak k=\mathfrak g.
$$

**Definition.** Two such splittings for $`\mathfrak p_+`$ and
$`\mathfrak p_-`$ are *opposite with grading element $`a`$* if $`a`$ is
central in $`\mathfrak l`$ and fixed by $`H`$, their images span
$`\mathfrak g`$, and $`\ker r_+`$ and $`\ker r_-`$ are spanned by
eigenvectors of $`\mathrm{ad}(t_\pm a)`$ with respectively
strictly positive and strictly negative real eigenvalues.
For the complexifications of opposite real parabolics take $`a`$ in
the open positive chamber of their common split component. The
splitting alone makes no assertion of positivity.

**Lemma.** Interchanging the two splittings changes the grading
element to $`-a`$.

**Proof.** The sum condition is symmetric and the eigenvalues change
sign under negation. $`\square`$
