---
id: unitary_shimura.compact_multiplicity_weyl_action
title: The Weyl representation on the contravariant multiplicity space
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.normalized_principal_series
- unitary_shimura.compact_coinduction_exactness
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Definition 10.5 and equation (10.6), p. 728
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityWeylAction
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityPrincipalSeries
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerIsotypicMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityDuality
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityIrreducibility
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence
  declarations:
  - Langlands.RealCoveringGroups.CompactMultiplicity
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentation
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentation_apply
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentation_apply_denominator
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentationEquivNormalizer
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentationCongr
  - Langlands.RealCoveringGroups.exists_compactMultiplicityEquiv_normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.normalizerIsotypicSubrepresentation
  - Langlands.RealCoveringGroups.normalizerIsotypicEvaluationEquiv
  - Langlands.RealCoveringGroups.normalizerMultiplicityDualEquiv
  - Langlands.RealCoveringGroups.compactMultiplicityRepresentation_irreducible_iff
  - Langlands.RealCoveringGroups.irreducible_dual_iff
  - Langlands.RealCoveringGroups.nonempty_representation_equiv_doubleDual
  - Langlands.RealCoveringGroups.nonempty_representation_equiv_of_isotypic_of_injective
  - Langlands.RealCoveringGroups.nonempty_compactMultiplicity_equiv_dual_of_tensor
---

# The Weyl representation on the contravariant multiplicity space

Let $`A`$ be the split Cartan and $`K`$ the maximal compact subgroup in the
linear case. In the covering case use their inverse images. Put
$`M=A\cap K`$, $`N=K\cap N_G(A)`$, and $`W=N/M`$, with $`G`$ denoting the
ambient group in either case. Let $`(\delta,F_\delta)`$ be the inducing
representation of $`M`$, and let $`\mu_0`$ be its pseudospherical extension
to $`K`$ on $`F_\delta`$.

**Definition.** For a representation $`(\mu,V_\mu)`$ of $`K`$, set

$$
V_\mu[\delta]=\mathrm{Hom}_M(V_\mu,F_\delta).
$$

For $`n\in N`$, the class of $`n`$ in $`W`$ acts on $`V_\mu[\delta]`$ by

$$
f\longmapsto \mu_0(n)\circ f\circ \mu(n^{-1}).
$$

**Proof.** Conjugation of linear maps
by the two representations defines an action of $`N`$ on
$`\mathrm{Hom}_{\mathbb C}(V_\mu,F_\delta)`$. Its $`M`$-fixed subspace
is precisely the space of $`M`$-equivariant maps. Since $`M`$ is normal
in $`N`$, the fixed subspace is $`N`$-stable. Every element of $`M`$ acts
trivially on that subspace, so the action descends to $`W`$. $`\square`$

**Proposition.** If $`e:V_\mu\to V_\eta`$ is an isomorphism of
$`K`$-representations, the map $`f\mapsto f\circ e^{-1}`$ is an isomorphism
of $`W`$-representations from $`V_\mu[\delta]`$ to $`V_\eta[\delta]`$.

**Proof.** Both $`e`$ and $`e^{-1}`$ commute with the corresponding $`M`$-actions,
so precomposition with either preserves equivariance. The identity
$`\mu(n^{-1})e^{-1}=e^{-1}\eta(n^{-1})`$ proves equivariance for $`W`$. $`\square`$

**Proposition (Frobenius reciprocity).** For every smooth finite-dimensional
compact representation $`\mu`$ and every complex inducing parameter $`\nu`$,
evaluation at the identity gives a complex-linear isomorphism

$$
\mathrm{Hom}_K(V_\mu,I(\delta,\nu))\xrightarrow{\sim}V_\mu[\delta],
\qquad T\longmapsto\bigl(v\longmapsto T(v)(1)\bigr).
$$

**Proof.** Write $`\sigma_\nu`$ for the normalized inducing representation
of $`B`$. Its restriction to $`M=B\cap K`$ equals $`\delta`$, since the projection
to $`M`$ restricts to the identity and the split logarithm vanishes on $`M`$.
Given $`f\in V_\mu[\delta]`$, the inverse sends $`f`$ to the map

$$
v\longmapsto\bigl(bk\longmapsto \sigma_\nu(b)f(\mu(k)v)\bigr).
$$

If $`bk=b'k'`$, then $`b'^{-1}b=k'k^{-1}\in M`$, and $`M`$-equivariance of $`f`$
makes the two values equal. The smooth Borel–compact factorization gives
smooth functions. Their right translates satisfy $`T_f(v)(gx)=T_f(\mu(x)v)(g)`$
for $`x\in K`$, so they lie in the $`K`$-finite principal series and $`T_f`$ is
$`K`$-equivariant. Evaluation at the identity recovers $`f`$. Conversely,
left covariance and $`K`$-equivariance recover $`T(v)(bk)`$ from the values
$`T(\mu(k)v)(1)`$. $`\square`$

**Proposition (Irreducibility).** Suppose $`V_\mu`$ is finite-dimensional and
$`F_\delta`$ is irreducible. The Weyl representation on $`V_\mu[\delta]`$
is irreducible if and only if $`N`$ acts irreducibly on the $`\delta`$-isotypic
subspace $`S`$ of $`V_\mu`$.

**Proof.** Put $`E=\mathrm{Hom}_M(F_\delta,V_\mu)`$. The subspace $`S`$
is the sum of the images of elements of $`E`$. Evaluation induces an
$`N`$-equivariant isomorphism $`E\otimes F_\delta\simeq S`$, by semisimplicity
for the finite group $`M`$ and Schur's lemma. On $`E`$, an element $`n\in N`$
acts by $`a\mapsto\mu(n)\circ a\circ\mu_0(n^{-1})`$. On $`F_\delta`$ it acts
through $`\mu_0`$.
The pairing of $`V_\mu[\delta]`$ with $`E`$ sends $`(f,a)`$ to the scalar
of $`f\circ a`$. It is nondegenerate because a nonzero $`f`$ splits as an
$`M`$-equivariant surjection and a nonzero $`a`$ splits as an $`M`$-equivariant
injection. Simultaneous conjugation of $`f`$ and $`a`$ conjugates their composite
by $`\mu_0(n)`$, which preserves its scalar. Hence $`V_\mu[\delta]\simeq E^*`$
as $`W`$-representations. Annihilators give the equivalence of irreducibility
for $`E^*`$ and $`E`$, and the normalizer tensor correspondence gives the
equivalence for $`E`$ and $`S`$. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizerIsotypicMultiplicity.lean#L38) includes supplementary proofs for this entry.
