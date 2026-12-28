---
id: harish_chandra.test_vector
title: A vector controlling a complex coefficient and its derivatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.direction_bound
- harish_chandra.dual_squares
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.TestVector
  declarations:
  - Langlands.HarishChandra.Casimir.test_vector
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A vector controlling a complex coefficient and its derivatives

**Lemma.** Let $`V`$ be a finite-dimensional real vector space with a positive definite inner product on $`V^*`$. Let the transposes $`A_k^*`$ be isometries and $`D_j^*`$ skew symmetric. Suppose $`-\sum_j D_j^2=c\thinspace1`$ with $`c\le b`$. For every nonzero real linear map $`\ell:V\to\mathbb C`$ there is $`v\in V`$ with $`\ell(v)\ne0`$ and

$$
 |\ell(A_kv)|\le2|\ell(v)|,\qquad
 |\ell(D_j A_k v)|\le 2(1+\sqrt{\max(b,0)})|\ell(v)|
$$

for every $`k,j`$.

**Proof.** Write $`\ell=x+\sqrt{-1}y`$. Choose $`t`$ among $`x,y`$ of greater or equal norm, and let $`v`$ represent the real functional $`u\mapsto (u,t)`$ on $`V^*`$. Then $`0<\Vert t\Vert^2=t(v)\le|\ell(v)|`$. By the sum of squares identity,
$`\sum_j\Vert D_j^*u\Vert^2=c\Vert u\Vert^2`$. Cauchy–Schwarz applied to $`A_k^*u`$ and $`A_k^*D_j^*u`$ against $`t`$, first with $`u=x`$ and then with $`u=y`$, gives the two estimates. $`\square`$
