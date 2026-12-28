---
id: unitary_shimura.smooth_compact_realization
title: Smooth compact realization of induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite
- unitary_shimura.compact_induction_multiplicity_one
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.smooth_locally_finite_subrepresentations
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinducedRestriction
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInductionMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationAction
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.SmoothFiniteCoinduction
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothCompactRealization
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalCompactMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ComponentSphericalMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducedActionReparametrization
  declarations:
  - Langlands.RealCoveringGroups.restrictCoinduced
  - Langlands.RealCoveringGroups.restrictCoinduced_injective
  - Langlands.RealCoveringGroups.extendCoinduced
  - Langlands.RealCoveringGroups.restrictCoinduced_extendCoinduced
  - Langlands.RealCoveringGroups.kFiniteVectors
  - Langlands.RealCoveringGroups.smoothFiniteCoinducedSubrepresentation
  - Langlands.RealCoveringGroups.contMDiff_finiteRepresentation_action
  - Langlands.RealCoveringGroups.exists_equiv_smoothFiniteCoinduced_restriction
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_smoothFiniteCoinduced_compact
  - Langlands.RealCoveringGroups.finrank_intertwiningMap_smoothFiniteCoinduced
  - Langlands.RealCoveringGroups.nonempty_equiv_restriction_of_smoothFiniteCoinduced_subquotient
  - Langlands.RealCoveringGroups.finrank_invariants_eq_finrank_intertwiningMap_trivial
  - Langlands.RealCoveringGroups.finrank_invariants_smoothFiniteCoinduced_eq_one
  - Langlands.RealCoveringGroups.exists_orbitFunction_smoothFiniteCoinduced_compact
  - Langlands.RealCoveringGroups.injective_eval_one_invariants_coind_subrepresentation
  - Langlands.RealCoveringGroups.finrank_invariants_smoothFiniteCoinduced_compact_comp_eq_one
  - Langlands.RealCoveringGroups.finrank_invariants_of_equiv
  - Langlands.RealCoveringGroups.irreducible_complex_line
  - Langlands.RealCoveringGroups.finrank_invariants_smoothFiniteCoinduced_comp_eq_one_of_components
  - Langlands.RealCoveringGroups.contMDiff_representation_of_trivial_on_open_subgroup
  - Langlands.RealCoveringGroups.mem_kFiniteVectors_comp_iff_of_surjective
  - Langlands.RealCoveringGroups.exists_equiv_smoothFiniteCoinduced_comp_surjective
verification:
  alignment: pending
---

# Smooth compact realization of induction

Let $`G`$ be a group, $`B,K\leq G`$, and $`M=B\cap K`$. Let $`\sigma`$
be a representation of $`B`$ on a finite-dimensional complex vector space
$`V`$.

**Definition.** The space of equivariant functions for $`\sigma`$ consists
of the functions $`F:G\to V`$ satisfying $`F(bg)=\sigma(b)F(g)`$ for all
$`b\in B`$ and $`g\in G`$. Its action is right translation. A vector in
a $`K`$-representation is *$`K`$-finite* if it belongs to a
finite-dimensional $`K`$-invariant subspace. If $`G`$ is a real Lie group,
the smooth, $`K`$-finite equivariant functions form a $`K`$-subrepresentation.

**Lemma (surjective change of the acting group).** Let $`q:K'\to K`$
be a surjective homomorphism of monoids, and let $`\rho`$ be a complex
representation of $`K`$ on $`V`$. A vector is $`K'`$-finite for
$`\rho\circ q`$ if and only if it is $`K`$-finite for $`\rho`$.

**Proof.** A complex subspace is invariant under $`\rho(K)`$ if and only
if it is invariant under $`\rho(q(K'))`$, since $`q(K')=K`$. Its
dimension is unchanged. Apply the definition of a finite vector.
$`\square`$

**Corollary.** Let $`G`$ be a real Lie group, let $`i:K\to G`$ and
$`\varphi:B\to G`$ be homomorphisms of monoids, and let $`\sigma`$
be a representation of $`B`$ on a finite-dimensional complex vector
space $`V`$. Let $`q:K'\to K`$ be surjective. The identity on functions
identifies the smooth $`K'`$-finite functions satisfying
$`f(\varphi(b)g)=\sigma(b)f(g)`$ with the smooth $`K`$-finite functions
satisfying the same covariance. It intertwines the $`K'`$-action through
$`i\circ q`$ with the pullback of the $`K`$-action through $`i`$.

**Proof.** The smoothness and covariance conditions are identical. The
preceding lemma identifies the two finiteness conditions. Both actions on
the same function have value $`f(g\thinspace i(q(k')))`$ at $`g`$, so the identity
intertwines the actions. $`\square`$

**Lemma.** Suppose $`G=BK`$. Restriction to $`K`$ is a $`K`$-equivariant
linear isomorphism onto the space of equivariant functions on $`K`$ for
$`\sigma|_M`$. For any factorization $`g=bk`$, the inverse sends
$`f:K\to V`$ to the function with value $`\sigma(b)f(k)`$ at $`g`$.

**Proof.** The transformation law forces the stated inverse formula.
If $`bk=b'k'`$, then $`b^{-1}b'=kk'^{-1}\in M`$, so
$`\sigma(b)f(k)=\sigma(b')f(k')`$. Thus the formula is independent of
the factors. It satisfies the transformation law, and restriction
recovers $`f`$ by using the factors $`1,k`$. Restriction commutes with
right translation by $`K`$. $`\square`$

**Theorem.** Suppose $`G`$ and $`K`$ are real Lie groups, the inclusion
$`K\hookrightarrow G`$ is smooth, and $`B`$ is equipped with a real
manifold structure. Suppose there are smooth maps $`b:G\to B`$ and
$`k:G\to K`$ with $`g=b(g)k(g)`$ for every $`g\in G`$. If the inducing
action $`(b,v)\mapsto\sigma(b)v`$ is smooth, restriction gives an
isomorphism of the spaces of smooth $`K`$-finite equivariant functions.
In particular, if $`\mu`$ is a smooth $`K`$-representation on $`V`$
and $`\sigma|_M=\mu|_M`$ is irreducible, then $`\mu`$ has multiplicity
one in the smooth $`K`$-finite equivariant functions on $`G`$.

**Proof.** Restriction preserves smoothness by the inclusion hypothesis.
The extension $`g\mapsto\sigma(b(g))f(k(g))`$ is smooth by the
hypotheses on the factor maps and the action. Equivariance of the two
inverse maps preserves $`K`$-finiteness. For the multiplicity assertion,
the orbit functions $`k\mapsto\mu(k)v`$ are smooth and span the image
of the $`K`$-equivariant map from $`V`$ to functions on $`K`$. They are
therefore $`K`$-finite. The
[[node:unitary_shimura.compact_induction_multiplicity_one|multiplicity-one lemma]]
then applies in the compact realization. $`\square`$

**Lemma.** Let $`K`$ be a group, and let $`V,W`$ be complex
representations. Every equivariant complex-linear isomorphism
$`e:V\to W`$ restricts to an isomorphism $`V^K\to W^K`$.
Consequently the fixed spaces have equal dimensions whenever either is
finite-dimensional.

**Proof.** If $`v\in V^K`$, then
$`k e(v)=e(kv)=e(v)`$ for every $`k\in K`$. The same argument
applied to $`e^{-1}`$ proves that these restrictions are inverse.
$`\square`$

**Lemma.** Every complex representation on the line $`\mathbb C`$
is irreducible.

**Proof.** Its invariant complex subspaces are complex subspaces of
$`\mathbb C`$, hence are either zero or the whole line. The line is
nonzero. $`\square`$

**Lemma.** Let $`K`$ be a real Lie group, let $`L\leq K`$ be
open, let $`V`$ be a complex normed vector space, and let
$`\mu:K\to\mathrm{GL}_{\mathbb C}(V)`$ be a representation
with $`\mu|_L=1`$. For every $`v\in V`$, the orbit map
$`k\mapsto\mu(k)v`$ is smooth.

**Proof.** For every $`k\in K`$ and $`l\in L`$,
$`\mu(kl)v=\mu(k)\mu(l)v=\mu(k)v`$. Each coset $`kL`$ is
open, so the orbit map is locally constant and therefore smooth.
$`\square`$

**Lemma.** Let $`\rho`$ be a complex representation of a group
$`K`$ on $`W`$, and let $`\mathbf 1`$ denote the trivial
representation of $`K`$ on $`\mathbb C`$. Evaluation at
$`1\in\mathbb C`$ is a complex-linear isomorphism

$$
\mathrm{Hom}_K(\mathbf 1,W)\simeq W^K.
$$

Consequently, these two spaces have equal dimensions whenever
either is finite-dimensional.

**Proof.** An equivariant linear map sends $`1`$ to a fixed vector.
For a fixed vector $`w`$, the map $`c\mapsto cw`$ is equivariant.
These constructions are complex-linear and mutually inverse.
$`\square`$

**Corollary.** Suppose the smooth factorization hypotheses of the
theorem hold, let $`V=\mathbb C`$, and assume that
$`\sigma|_M=1`$. Then the smooth $`K`$-finite equivariant
functions on $`G`$ have a one-dimensional $`K`$-fixed subspace.

**Proof.** The trivial representation on $`\mathbb C`$ is smooth,
and its restriction to $`M`$ is irreducible. The theorem gives
multiplicity one for this representation. The lemma identifies its
multiplicity space with the fixed subspace. Equivalently, restriction
to $`K`$ identifies the fixed vectors with the constant functions.
$`\square`$

**Lemma (evaluation on fixed covariant functions).** Let $`G,K`$ be groups,
let $`i:K\to G`$ be a homomorphism, let $`B\leq G`$, and let
$`\sigma:B\to\mathrm{GL}_{\mathbb C}(V)`$ be a representation
on a complex vector space $`V`$. Let $`W`$ be a complex subspace of the
functions $`f:G\to V`$ satisfying $`f(bg)=\sigma(b)f(g)`$ for every
$`b\in B`$ and $`g\in G`$. Suppose that $`W`$ is invariant under
$`R(k)f(g)=f(gi(k))`$ for every $`k\in K`$. Let $`L\leq K`$,
and suppose that every $`g\in G`$ has the form $`g=bi(l)`$, with
$`b\in B`$ and $`l\in L`$. Then evaluation at the identity is an
injective complex-linear map $`W^L\to V`$, where
$`W^L=\lbrace f\in W:R(l)f=f\text{ for every }l\in L\rbrace`$.

**Proof.** For $`f\in W^L`$ and $`g=bi(l)`$, covariance and
$`L`$-invariance give

$$
f(g)=\sigma(b)f(i(l))=\sigma(b)f(1).
$$

Thus two functions in $`W^L`$ with the same value at the identity
agree at every point of $`G`$. Evaluation is complex-linear.
$`\square`$

**Corollary (fixed vectors in the scalar compact realization).** Let
$`K`$ be a real Lie group, let $`M,L\leq K`$, and suppose that
$`K=ML`$. Let $`\mu:K\to\mathbb C^\times`$ be a smooth character
with $`\mu|_L=1`$. Let $`W_\mu`$ be the space of smooth, right
$`K`$-finite functions $`f:K\to\mathbb C`$ satisfying
$`f(mk)=\mu(m)f(k)`$ for every $`m\in M`$ and $`k\in K`$.
Evaluation gives a complex-linear isomorphism

$$
W_\mu^L\longrightarrow\mathbb C,\qquad f\longmapsto f(1).
$$

In particular, $`\dim_{\mathbb C}W_\mu^L=1`$.

**Proof.** The lemma, with $`G=K`$, $`i=\mathrm{id}_K`$, and
$`B=M`$, gives injectivity. For $`c\in\mathbb C`$, define
$`f_c(k)=\mu(k)c`$. This function is smooth and satisfies the required
covariance. For every $`u,k\in K`$, one has
$`R(u)f_c(k)=\mu(u)f_c(k)`$, so the right translates of $`f_c`$
span a space of dimension at most one. Moreover, $`f_c`$ is fixed by
$`L`$, and $`f_c(1)=c`$. Thus $`c\mapsto f_c`$ is the inverse
of evaluation. $`\square`$

For a finite-dimensional representation, smoothness of the inducing
action follows from smoothness of all orbit maps. Indeed, on expanding a
variable vector in a finite real basis, the action is a finite sum of the
orbit maps of the basis vectors multiplied by the corresponding linear
coordinate functions. The hypotheses on the factor maps are the
geometric part of the Iwasawa decomposition. They must be established
for the original real groups and their covers to apply the theorem there.

**Proposition.** Retain the smooth compact realization hypotheses and
assume that $`K`$ is compact Hausdorff. Let $`\mu`$ be a finite-dimensional
smooth complex representation of $`K`$. Suppose that $`\mu|_M`$ and
$`\sigma|_M`$ are irreducible. If a compact subquotient of the smooth
$`K`$-finite induction admits a nonzero intertwiner from $`\mu`$, then
$`\mu|_M\simeq\sigma|_M`$.

**Proof.** The numerator of the subquotient has a smooth locally finite
$`K`$-action, since it injects equivariantly into the induction. By
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|compact exactness]],
lift the nonzero intertwiner to the numerator and compose with the
inclusion. Its image in the compact realization is still nonzero.
Evaluation at the identity is a nonzero intertwiner of the two
restrictions, by the
[[node:unitary_shimura.compact_induction_multiplicity_one|coinduced occurrence lemma]].
Schur's lemma gives the claimed isomorphism. $`\square`$
