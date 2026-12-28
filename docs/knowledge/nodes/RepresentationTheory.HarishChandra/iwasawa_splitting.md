---
id: harish_chandra.iwasawa_splitting
title: The compact complement in the infinitesimal Iwasawa decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_projection
- harish_chandra.parabolic_splitting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IwasawaSplitting
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.iwasawa
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The compact complement in the infinitesimal Iwasawa decomposition

**Proposition.** For a
[[node:harish_chandra.parabolic_splitting|splitting]] over a closed
embedding of pairs there exist linear maps $`u\colon\mathfrak g\to \mathfrak p`$, $`s\colon\mathfrak g\to\mathfrak k`$ and
$`R\colon\mathfrak k\to\mathfrak h`$ such that

$$
     ju+\kappa_K s=1,\qquad uj=1,\qquad R\thinspace di=1,\qquad
     s\kappa_K=1-di\thinspace R.
$$

Moreover, $`s\kappa_K[sX,Z]=[sX,Z]`$ whenever $`s\kappa_K Z=0`$.

**Proof.** Restrict the [[node:harish_chandra.compact_projection|compact
Levi projection]] to $`\mathfrak k`$ to obtain $`R`$. Choose any linear
right inverse $`(u_0,s_0)`$ to $`(Y,Z)\mapsto jY+\kappa_K Z`$ and put

$$
   u=u_0+t\kappa_H R s_0,\qquad s=s_0-di\thinspace R s_0 .
$$

Then $`ju+\kappa_K s=1`$ by compatibility and $`Rs=0`$. The intersection
hypothesis gives $`\kappa_K Z\in j\mathfrak p`$ precisely when
$`Z=di\thinspace R Z`$. Apply this to $`s(jY)`$ to obtain $`sj=0`$, hence $`uj=1`$.
Apply it to $`Z-s\kappa_K Z`$ to obtain the stated formula for
$`s\kappa_K`$. If $`s\kappa_K Z=0`$, then $`Z=di\thinspace RZ`$ and $`[sX,Z]`$
lies in $`\ker R`$ by infinitesimal invariance. This gives the final
assertion. $`\square`$
