---
id: harish_chandra.weak_integral
title: Representability of equivariant scalar pairings
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_multiplicity
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeakIntegral
  declarations:
  - Langlands.HarishChandra.finite_test
  - Langlands.HarishChandra.weakly_represented
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Representability of equivariant scalar pairings

**Lemma.** Let $`q\colon W\to F^*`$ be a linear map with finite-dimensional
range. A functional $`z\in F^*`$ belongs to its range if
$`z(f)=0`$ for every $`f`$ annihilated by all $`q(w)`$.

**Proof.** The annihilator in $`F^*`$ of the common kernel in $`F`$ of a
finite-dimensional subspace of $`F^*`$ is that subspace. Apply this
double annihilator identity to $`q(W)`$. $`\square`$

**Theorem.** Let $`H`$ be a complex reductive algebraic group. Let $`E,V`$
be rational $`H`$-modules, $`E`$ admissible, and $`F`$ a locally finite
$`H`$-module. Let $`q\colon E\to F^*`$ and $`p\colon V\to F^*`$ be
$`H`$-equivariant. Suppose for every $`f\in F`$ that

$$
 (\forall x\in E,\space q(x)(f)=0)\quad\Longrightarrow\quad
 (\forall v\in V,\space p(v)(f)=0).
$$

Then for each $`v\in V`$ there exists $`x\in E`$ such that $`q(x)=p(v)`$.

**Proof.** Take a finite rational submodule $`U\subset V`$ containing $`v`$.
Put $`D=\mathrm{Hom}_H(U,E)`$, finite-dimensional by
[[node:harish_chandra.finite_multiplicity|finite multiplicity]]. Consider
$`D\to F^*`$, $`A\mapsto q(Av)`$. To apply the lemma, fix $`f`$ annihilated by
this map and choose a finite submodule $`T\subset F`$ containing $`f`$.
Denote by $`q_T,p_T`$ the restrictions of $`q,p|_U`$ to tests in $`T`$.
The lemma applied to $`q_T`$ shows $`p_T(U)\subseteq q_T(E)`$, since
$`T^*`$ is finite-dimensional. By
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|equivariant lifting]]
for the semisimple module $`E`$, there is $`A\in D`$ with $`q_T A=p_T`$.
It follows that $`p(v)(f)=q(Av)(f)=0`$. The lemma now gives the assertion
with $`x=Av`$ for a single $`A`$ valid for all $`f`$. $`\square`$
