---
id: harish_chandra.regular_separation
title: Left invariant regular functions separate the compact cosets
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_action
- harish_chandra.dual_separation
- harish_chandra.finite_transpose
- harish_chandra.compact_bilinear
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularSeparation
  declarations:
  - Langlands.HarishChandra.Parabolic.separate_orbit
  - Langlands.HarishChandra.Parabolic.separate_cosets
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Left invariant regular functions separate the compact cosets

**Lemma.** Let $`H\subset K`$ be a reductive algebraic subgroup. Let
$`(\pi,W)`$ be a finite-dimensional rational $`K`$-module, $`v\in W`$,
$`\ell\in W^*`$, and $`x\in K`$. Suppose $`\ell(\pi(h)v)=0`$ for all $`h\in H`$
and $`\ell(\pi(x)v)\ne0`$. Then a regular left $`H`$-invariant function
distinguishes $`x`$ from the identity.

**Proof.** Let $`S`$ be the subspace of vectors whose $`H`$-translates
are annihilated by $`\ell`$. By complete reducibility take an
$`H`$-equivariant projection $`p`$ onto $`S`$. Since $`v\in S`$ and
$`\pi(x)v\notin S`$, one has $`\pi(x)^{-1}p\pi(x)v\ne v`$.
Choose $`u\in W^*`$ separating these two vectors. The function

$$
 k\longmapsto u(\pi(k)^{-1}p\pi(k)v)
$$

is left $`H`$-invariant by equivariance of $`p`$. It is regular since it
is a coefficient of the rational
[[node:harish_chandra.compact_bilinear|tensor product]] of $`W`$ with
its [[node:harish_chandra.finite_transpose|dual]]. $`\square`$

**Theorem.** Let $`i\colon H\to K`$ be an algebraic group homomorphism
with surjective restriction on coordinate rings, and suppose $`H`$ is
reductive. Regular functions invariant under left translation by $`i(H)`$
separate distinct cosets in $`i(H)\backslash K`$.

**Proof.** By right translation it suffices to distinguish $`x\notin i(H)`$
from the identity. Some regular function $`f`$ vanishes on $`i(H)`$ and is
nonzero at $`x`$. Indeed, otherwise evaluation at $`x`$ descends along
$`\mathbb C[K]\twoheadrightarrow\mathbb C[H]`$, giving a point $`h\in H`$
with $`i(h)=x`$. Choose a finite-dimensional submodule of the
[[node:harish_chandra.regular_action|right regular representation]]
containing $`f`$. Apply the lemma with $`v=f`$ and evaluation at the
identity as $`\ell`$. $`\square`$
