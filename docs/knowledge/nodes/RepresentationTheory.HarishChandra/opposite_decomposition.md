---
id: harish_chandra.opposite_decomposition
title: Direct sum with the opposite radical
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeDecomposition
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.decomposition
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Direct sum with the opposite radical

**Proposition.** Let $`(\mathfrak p_+,\mathfrak p_-)`$ be
[[node:harish_chandra.parabolic_splitting|opposite parabolics]] for
the grading element $`a`$. With $`\mathfrak n_+=\ker r_+`$,

$$
  \mathfrak p_-\oplus\mathfrak n_+\longrightarrow\mathfrak g,\qquad
  (Y,Z)\longmapsto j_-Y+j_+ Z
$$

is a linear isomorphism.

**Proof.** Every $`X\in\mathfrak p_+`$ is the sum of $`t_+ r_+ X`$ and
$`X-t_+ r_+ X\in\mathfrak n_+`$. The image of the former lies in the
common Levi, so surjectivity follows from the sum of the two
parabolics. The image of $`\mathfrak n_+`$ is in the sum of the strictly
positive eigenspaces of $`\mathrm{ad}(b(a))`$. The image of
$`\mathfrak p_-`$ lies in the sum of the zero and strictly negative
eigenspaces, since $`a`$ is central in the Levi. Independence of
eigenspaces gives injectivity. $`\square`$
