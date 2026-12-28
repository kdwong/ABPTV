---
id: harish_chandra.induction_stages
title: Normalized parabolic induction in stages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.traces_stages
- harish_chandra.compact_stages
- harish_chandra.compact_realization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InductionStages
  declarations:
  - Langlands.HarishChandra.Parabolic.induction_stages
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Normalized parabolic induction in stages

**Notation.** Write $`Q=LU`$, $`B=MN_B\subset L`$, $`P=BU`$. Let
$`c\colon\mathfrak p\to\mathfrak q`$, $`y\colon\mathfrak b\to\mathfrak l`$,
$`j\colon\mathfrak q\to\mathfrak g`$ be the inclusions and
$`r\colon\mathfrak q\to\mathfrak l`$, $`s\colon\mathfrak p\to\mathfrak b`$,
$`z\colon\mathfrak b\to\mathfrak m`$ the projections. Thus $`rc=ys`$.
Let $`i\colon H\to K`$ and $`m\colon C\to H`$ be the corresponding compact
inclusions. Fix Lie characters $`\lambda`$ of $`\mathfrak l`$ and $`\nu,\mu`$
of $`\mathfrak m`$ such that

$$
 \mu(zsA)=\lambda(rcA)+\nu(zsA)\qquad(A\in\mathfrak p).
$$

**Theorem.** Suppose the hypotheses on the radical sequence of
[[node:harish_chandra.traces_stages|additivity of half traces]] hold
and $`\mathfrak g=jc(\mathfrak p)+\mathfrak k`$.
Let $`E`$ be a representation of $`(\mathfrak m,C)`$. Let $`W`$ be a
representation of $`(\mathfrak l,H)`$ with $`C`$-equivariant evaluation
$`b\colon W\to E`$ satisfying the normalized $`\mathfrak b`$-covariance
at parameter $`\nu`$. Let $`V`$ be a $`(\mathfrak g,K)`$-module with
$`H`$-equivariant evaluation $`a\colon V\to W`$ satisfying the normalized
$`\mathfrak q`$-covariance at parameter $`\lambda`$. Suppose both evaluations
satisfy the separation and regular section hypotheses of
[[node:harish_chandra.compact_stages|compact restriction in stages]].
There is a unique isomorphism

$$
 T\colon V\xrightarrow{\thickspace\sim\thickspace} I_P^G(E,\mu),\qquad
 (Tv)(1)=b(a(v)).
$$

**Proof.** The two covariance identities and additivity of the half
traces give

$$
 ba(A v)=zs(A)\thinspace ba(v)+(\mu(zsA)+\rho_P(A))ba(v)
 \qquad(A\in\mathfrak p).
$$

Equivariance for $`C`$ follows by composition. Lift $`ba`$ by Frobenius
reciprocity, which also proves uniqueness. The composite induces a
bijection onto the regular compact sections by compact restriction in
stages. Apply [[node:harish_chandra.compact_realization|the compact
realization theorem]]. $`\square`$
