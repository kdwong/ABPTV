---
id: harish_chandra.compact_accretive
title: Accretivity from the maximum on the compact real form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_directions
- harish_chandra.regular_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactAccretive
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactDirections.maximum
  - Langlands.HarishChandra.Jacquet.CompactDirections.accretive
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Accretivity from the maximum on the compact real form

**Proposition.** Suppose $`r:\mathcal A\to C(L,\mathbb C)`$ and $`D_j`$ satisfy the compact direction condition, $`L`$ compact. Let $`T f=bf+\sum_j c_jD_j f`$. Suppose $`\mathrm{Re}r(b)\ge0`$ and $`r(c_j)`$ is real for each $`j`$. Then

$$
 \Vert r(f)\Vert_\infty\le \Vert r(f+tTf)\Vert_\infty\qquad(t\ge0).
$$

**Proof.** Take a point where $`|r(f)|`$ is maximal. Differentiating the squared modulus along the real tangent curves gives $`\mathrm{Re}(\overline{r(f)}\thinspace r(D_jf))=0`$. At that point $`\mathrm{Re}(\overline{r(f)}\thinspace r(Tf))=\mathrm{Re}r(b)|r(f)|^2\ge0`$. Expand the squared modulus at the same point. $`\square`$
