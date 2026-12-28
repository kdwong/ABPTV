---
id: unitary_shimura.compact_component_coinduction
title: Spherical multiplicity under compact coinduction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_component_multiplicity
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentCoinduction
  declarations:
  - Langlands.RealCoveringGroups.coindEvaluationOnCartan
  - Langlands.RealCoveringGroups.coindEvaluationOnCartan_injective
  - Langlands.RealCoveringGroups.finiteDimensional_coind_of_compact_factorization
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityCoindEquiv
verification:
  alignment: pending
---

# Spherical multiplicity under compact coinduction

**Proposition.** Let $`A,K,H`$ be subgroups of a group $`G`$, with $`H\leq K`$.
Put $`M=A\cap K`$ and $`M_H=M\cap H`$. Suppose $`M`$ is finite and $`K=MH`$.
For a complex $`H`$-module $`E`$, let $`V=\mathrm{Coind}_H^K E`$ be
the space of functions $`F:K\to E`$ satisfying $`F(hk)=hF(k)`$, with
$`K`$ acting by right translation. If $`E`$ is finite-dimensional, then
$`V`$ is finite-dimensional. Restriction along the $`H`$-intertwiner
$`j:E\to V`$ defined by $`j(v)(h)=hv`$ for $`h\in H`$ and $`j(v)(k)=0`$
for $`k\notin H`$ gives an isomorphism

$$
\mathrm{Hom}_M(V,\mathbb C)\space\simeq\
\mathrm{Hom}_{M_H}(E,\mathbb C).
$$

The isomorphism intertwines the spherical Weyl actions for the
identification of normalizer quotients induced by inclusion.

**Proof.** Taking inverses gives $`K=HM`$. A covariant function is
therefore determined by its restriction to the finite set $`M`$, which
proves the dimension assertion. An $`M`$-fixed covariant function is
determined by its value at the identity. Precomposition with $`j`$
intertwines the Weyl actions by the compact component comparison.

Write $`P=\sum_{m\in M}m`$ for the sum of the actions on $`V`$, and set
$`c=|M_H|`$. The operator $`P`$ has $`M`$-fixed image and satisfies $`Pm=P`$
for $`m\in M`$, by reindexing the sum. For a functional $`\lambda`$ fixed
by $`M_H`$, the functional $`F\mapsto c^{-1}\lambda((PF)(1))`$ is fixed
by $`M`$. Its restriction to $`j(E)`$ is $`\lambda`$, since in
$`(Pj(v))(1)`$ the terms indexed by $`M_H`$ are $`mv`$ and all other terms
are zero.

Suppose an $`M`$-invariant functional $`f`$ vanishes on $`j(E)`$. For $`F\in V`$,
put $`v=(PF)(1)`$. Covariance and $`M`$-invariance of $`PF`$ imply that $`v`$
is fixed by $`M_H`$. Therefore $`(Pj(v))(1)=cv`$, and the two $`M`$-fixed
functions $`Pj(v)`$ and $`cPF`$ agree by evaluation at the identity. Applying
$`f`$ to this equality gives $`0=c|M|f(F)`$. Both integers are positive,
so $`f=0`$. This proves injectivity. $`\square`$

**Corollary.** If $`H`$ is normal in $`K`$ and the finite-dimensional
representation $`E`$ has an $`H`$-invariant positive definite Hermitian form,
then $`\mathrm{Coind}_H^K E`$ has a $`K`$-invariant positive definite
Hermitian form and is semisimple.

**Proof.** Give the coinduced space the form

$$
\langle F,B\rangle_M=\sum_{m\in M}\langle F(m),B(m)\rangle_E.
$$

Evaluation on $`M`$ is injective, so the form is positive definite.
For $`g=hm\in K`$ and $`n\in M`$, the factorization
$`ng=(nhn^{-1})(nm)`$ has first factor in $`H`$. Covariance and the
$`H`$-invariance of the given form therefore turn the summand at $`ng`$
into the summand at $`nm`$. Right multiplication by $`m`$ permutes $`M`$,
so the form is $`K`$-invariant. The orthogonal complement of each
$`K`$-invariant subspace is then $`K`$-invariant. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/10_weyl_actions/compact_component_coinduction.md) includes supplementary proofs for this entry.
