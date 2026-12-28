---
id: harish_chandra.trace_invariance
title: Infinitesimal invariance of an algebraic compact average
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.algebraic_average
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.TraceInvariance
  declarations:
  - Langlands.HarishChandra.differential_fixed
  - Langlands.HarishChandra.trace_on_invariants
  - Langlands.HarishChandra.average_invariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal invariance of an algebraic compact average

**Notation.** Let $`(\mathfrak g,K)`$ be a Harish-Chandra pair with
$`\kappa\colon\mathfrak k\to\mathfrak g`$ the compact Lie inclusion,
and let $`(V,\rho,\sigma)`$ be an algebraic module. Suppose there are
linear maps $`j\colon\mathfrak p\to\mathfrak g`$,
$`r\colon\mathfrak g\to\mathfrak p`$, $`s\colon\mathfrak g\to\mathfrak k`$
such that $`jr+\kappa s=1`$. Fix a function $`\chi`$ on $`\mathfrak p`$ and
a linear form $`q`$ on $`V`$ satisfying

$$
 q(\sigma(jY)v)=\chi(Y)q(v),\qquad
 \mathrm{tr}_{\mathfrak k}(s\mathrm{ad}(X)\kappa)
 =-\chi(rX)
$$

for every $`X,Y,v`$. Write $`A\colon\mathfrak g\otimes V\to V`$ for the
action, $`A(X\otimes v)=\sigma(X)v`$.

**Lemma.** The compact Lie algebra kills every compact invariant vector.

**Proof.** Every matrix coefficient of the vector is constant. Its
differential at the identity is therefore zero. $`\square`$

**Proposition.** For every invariant tensor
$`t\in(\mathfrak g\otimes V)^K`$ one has $`q(At)=0`$.

**Proof.** Let $`C(X\otimes v)=q(v)sX`$ and let $`D(t)`$ be the endomorphism
of $`\mathfrak k`$ given by $`Z\mapsto C(\kappa(Z)t)`$, using the diagonal
action on the tensor product. Thus

$$
 D(X\otimes v)Z=q(\sigma(\kappa Z)v)sX-q(v)s[X,\kappa Z].
$$

The trace of the first term is $`q(\sigma(\kappa sX)v)`$ by the rank
one trace formula. The trace of the second term, including its sign,
is $`\chi(rX)q(v)=q(\sigma(jrX)v)`$. Therefore
$`\mathrm{tr}D(t)=q(At)`$ by linearity. For invariant $`t`$ the
preceding lemma gives $`D(t)=0`$. $`\square`$

**Theorem.** The [[node:harish_chandra.algebraic_average|invariant average]]
$`L`$ of $`q`$ satisfies $`L(\sigma(X)v)=0`$ for all $`X,v`$.

**Proof.** The action map $`A`$ is equivariant. Thus $`L A`$ is an invariant
functional on $`\mathfrak g\otimes V`$. On invariant tensors it agrees
with $`qA`$, hence vanishes by the proposition. The tensor product is
rational, hence semisimple. An invariant functional on it is determined
by its values on the invariant vectors. $`\square`$
