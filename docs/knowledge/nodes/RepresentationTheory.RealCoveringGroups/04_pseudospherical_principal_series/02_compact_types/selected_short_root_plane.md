---
id: unitary_shimura.selected_short_root_plane
title: A short-root plane in a prescribed self-centralizing long-root family
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.self_centralizing_root_detection
  - root_data.short_roots_in_long_orthogonal_families
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SelectedShortRootPlane
  declarations:
    - Langlands.RealCoveringGroups.exists_short_string_in_selfCentralizing_maximal_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A short-root plane in a prescribed self-centralizing long-root family

Retain the split semisimple Lie algebra, normalized root homomorphisms,
and fixed Lie algebra of
[[node:unitary_shimura.self_centralizing_root_detection|the root-detection proposition]].
Suppose that the root system $`R`$ is irreducible and not of type
$`G_2`$. Write $`\ell`$ for canonical squared root length.
Let $`S\subseteq R`$ be a finite strongly orthogonal family of
maximal-length roots whose compact generators span their common
centralizer in the fixed Lie algebra.

**Proposition.** For each $`\xi\in R`$ of strictly smaller than
maximal length, there exist distinct $`u,v\in S`$ and roots
$`\alpha,\gamma\in R`$ such that

$$
\ell(\alpha)=\ell(\gamma)=\ell(\xi),\qquad
u=\gamma+\alpha,\qquad v=-\gamma+\alpha,
$$

and

$$
\begin{aligned}
\langle u,\gamma^\vee\rangle&=2,&
\langle v,\gamma^\vee\rangle&=-2,\\
\langle u,\alpha^\vee\rangle&=2,&
\langle v,\alpha^\vee\rangle&=2,\\
\langle\alpha,u^\vee\rangle&=1,&
\langle\alpha,v^\vee\rangle&=1.
\end{aligned}
$$

**Proof.** The root-detection proposition implies that every root is
nonorthogonal to some member of $`S`$. Since $`R`$ is irreducible
and not of type $`G_2`$, its distinct squared root lengths have
ratio two. Thus $`\ell(j)=2\ell(\xi)`$ for every $`j\in S`$.
By the [[node:root_data.short_roots_in_long_orthogonal_families|orthogonal-family proposition]],
there exist distinct $`u,v\in S`$ and $`r,s\in\lbrace1,-1\rbrace`$
such that $`2\xi=ru+sv`$.

Reflections in $`u`$ and $`v`$ change the corresponding signs
independently because $`u`$ and $`v`$ are orthogonal. Applying
these reflections to $`\xi`$ gives a root $`\alpha`$ of the
same length with $`2\alpha=u+v`$. Put
$`\gamma=s_v\alpha=\alpha-v`$. Weyl invariance gives
$`\ell(\gamma)=\ell(\alpha)`$, and the asserted root
identities follow. Evaluation on $`u^\vee`$ and $`v^\vee`$
gives the last row of Cartan integers. Symmetry of the invariant form
and the ratio of squared lengths give the remaining rows.
This completes the proof.
