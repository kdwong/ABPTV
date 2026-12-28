---
id: harish_chandra.average_separation
title: Nondegeneracy of the averaged compact pairing
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.algebraic_average
- harish_chandra.trace_pairing
- harish_chandra.dual_separation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.AverageSeparation
  declarations:
  - Langlands.HarishChandra.average_separates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nondegeneracy of the averaged compact pairing

**Proposition.** Let $`K,H`$ be reductive affine groups and $`i\colon H\to K`$
an algebraic homomorphism. Let $`X`$ be a rational $`K`$-module, $`Y`$ a
$`K`$-module and $`E`$ a semisimple $`H`$-module. Suppose the translates of
an $`H`$-map $`p\colon X\to E`$ separate $`X`$. Let $`Q\colon Y\otimes X\to\mathbb C`$
be a linear form and let $`L`$ be a $`K`$-invariant form agreeing with $`Q`$
on all invariant tensors. Suppose that for every finite-dimensional
$`K`$-submodule $`U\subset X`$ and every $`H`$-map $`b\colon E\to U`$
there exists a $`K`$-map $`j\colon U^*\to Y`$ satisfying

$$
 Q(j\phi\otimes x)=\phi(bp(x))\qquad (\phi\in U^*,\space x\in X).
$$

Then $`L(y\otimes x)=0`$ for every $`y\in Y`$ implies $`x=0`$.

**Proof.** The right radical of $`L`$ is $`K`$-stable. Suppose it contains
a nonzero vector. Intersect the radical with a finite-dimensional
$`K`$-module containing this vector to obtain a nonzero module $`U`$.
Then $`a=p|_U`$ is nonzero by separation. The restriction of $`U`$ to $`H`$
is rational and semisimple. Choose $`b`$ with $`\mathrm{tr}(ba)\ne0`$
by the [[node:harish_chandra.algebraic_average|trace lemma]], and take
$`j`$ as in the assumption. By [[node:harish_chandra.trace_pairing|evaluation
on the identity tensor]], there is an invariant tensor in
$`Y\otimes U`$ whose value under $`Q`$ is $`\mathrm{tr}(ba)`$.
Its value under $`L`$ is equal to this trace by invariance of the tensor
and zero by the radical condition, a contradiction. $`\square`$
