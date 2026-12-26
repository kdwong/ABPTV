---
id: unitary_shimura.exceptional_ideal_root_geometry
title: Intrinsic exceptional root geometry
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.g2_noncompact_coroot_conjugacy
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExceptionalIdealRootGeometry
  declarations:
    - Langlands.RealCoveringGroups.exists_g2_spanning_stronglyOrthogonal_family_intrinsic
    - Langlands.RealCoveringGroups.exists_real_sl2Triple_of_g2_noncompact_imaginaryCoroot_intrinsic
verification: {}
---

# Intrinsic exceptional root geometry

Let $`\mathfrak q`$ be a finite-dimensional real semisimple Lie algebra,
$`\vartheta`$ a Cartan involution, and $`\mathfrak a`$ a split Cartan.
Lengths refer to the canonical positive root form of the indicated root system.

**Proposition.** If the root system of $`\mathfrak a`$ has type G2, there is
a strongly orthogonal set $`S`$ whose roots span $`\mathfrak a^*`$ and which
contains a root of each occurring length.

**Proof.** Write $`s,l`$ for a short and a long simple root. The roots
$`s`$ and $`3s+2l`$ are orthogonal and span $`\mathfrak a^*`$.
The G2 root list shows strong orthogonality and the asserted length property.
$`\square`$

**Proposition.** Let $`\mathfrak b`$ be a real Cartan whose complexification
has type G2. For every noncompact imaginary root $`\beta`$, there is a real
$`\mathfrak{sl}_2`$-triple $`(H,X,Y)`$ such that
$`\vartheta H=-H`$, $`\vartheta X=-Y`$,
$`\beta^\vee=i(X-Y)`$, and
$`\lbrace W:[H,W]=2W\rbrace=\mathbb R X`$.

**Proof.** Normalize the conjugate opposite root vectors and apply the
rank-one Cayley transformation. In G2, the integral pairing of two
nonparallel roots belongs to $`\lbrace0,\pm1,\pm3\rbrace`$. Consequently the
eigenvalue-two space of $`\mathrm{ad}(\beta^\vee)`$ is exactly its
one-dimensional root space. Cayley conjugacy and real descent give the
asserted real eigenspace identity. $`\square`$
