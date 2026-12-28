---
id: harish_chandra.positive_split_square
title: Positivity of the Killing form in a real split direction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_divergence
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveSplitSquare
  declarations:
  - Langlands.HarishChandra.Parabolic.positive_split_square
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Positivity of the Killing form in a real split direction

**Lemma.** Let $\mathfrak g$ be a finite-dimensional complex Lie algebra. Suppose that $\mathfrak g$ is spanned by eigenvectors of $\operatorname{ad}a$ with real eigenvalues and $a$ is noncentral. Then $\kappa_{\mathfrak g}(a,a)$ is real and strictly positive.

**Proof.** Choose a basis among the given vectors and write $r_i$ for its eigenvalues. At least one $r_i$ is nonzero, since otherwise $\operatorname{ad}a$ vanishes on a basis. Therefore $\operatorname{tr}((\operatorname{ad}a)^2)=\sum_i r_i^2>0$. $\square$
