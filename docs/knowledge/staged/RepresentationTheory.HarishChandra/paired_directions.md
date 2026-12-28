---
id: harish_chandra.paired_directions
title: Paired directions with a distinguished element in the kernel
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.paired_spectrum
- harish_chandra.orthogonal_completion
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PairedDirections
  declarations:
  - Langlands.HarishChandra.Casimir.paired_directions
---

# Paired directions with a distinguished element in the kernel

**Lemma.** Let $`U,W,D`$ satisfy the hypotheses of the singular direction lemma, and fix $`H\in W\cap\ker D`$. There exist a finite index set $`I`$, a distinguished $`h\in I`$, vectors $`Z_i\in U`$, $`X_i\in W`$ and numbers $`s_i\ge0`$ satisfying

$$
 DZ_i=-s_i X_i,\qquad DX_i=-s_i Z_i,\qquad
 s_i=0\space\Longrightarrow\space Z_i=0\text{ or }X_i=0 .
$$

The nonzero $`Z_i`$ are orthonormal. For $`z\in U`$ and $`v\in W`$,

$$
 z=\sum_i\langle Z_i,z\rangle Z_i,\qquad
 v=\sum_i\langle X_i,v\rangle X_i .
$$

One has $`X_h=H/\Vert H\Vert`$ if $`H\ne0`$ and $`X_h=0`$ otherwise.

**Proof.** Start with the singular directions on $`U`$. If $`s_i>0`$, then $`X_i=-D Z_i/s_i`$, and if $`s_i=0`$, then $`X_i=0`$. Thus every $`X_i`$ lies in the image of $`D`$. Complete the family in $`W`$ using the orthogonal completion lemma, taking zero vectors on the $`U`$ side and $`s_i=0`$ for the added directions. The last entry is the distinguished vector. The equations and expansions follow from the two lemmas. $`\square`$
