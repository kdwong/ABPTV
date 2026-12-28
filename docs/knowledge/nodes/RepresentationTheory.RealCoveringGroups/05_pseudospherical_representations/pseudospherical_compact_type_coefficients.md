---
id: unitary_shimura.pseudospherical_compact_type_coefficients
title: Reflection of compact-type coefficients in an affine family
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite_intertwiner_lifting
- unitary_shimura.compact_induction_multiplicity_one
- unitary_shimura.linear_pseudospherical_criteria
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.PseudosphericalCompactTypeCoefficients
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CommonCompactPrincipalSeries
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInducingManifoldDerivative
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLine
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.DistinguishedSubquotientOrbit
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.OriginalInducingParameterWeylAction
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InducingParameterAction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGenuineSimpleRootReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGeometricGenuineInducingData
  declarations:
  - Langlands.RealCoveringGroups.intertwiningMap_eq_of_agree_on_compactType_of_multiplicity_one
  - Langlands.RealCoveringGroups.compactType_coefficients_eq_of_nonzero_intertwiner
  - Langlands.RealCoveringGroups.compactType_coefficients_reflection_eq_of_affine_generators
  - Langlands.RealCoveringGroups.exists_compactType_subquotient_coefficients_eq_ambient
  - Langlands.RealCoveringGroups.exists_common_compact_principalSeries_of_discrete_cartan
  - Langlands.RealCoveringGroups.normalized_exponential_mvfderiv_three_parameters_vector
  - Langlands.RealCoveringGroups.compactPrincipalSeries_lieAction_affine_of_discrete_cartan
  - Langlands.RealCoveringGroups.exists_equiv_original_compactType_subquotients_of_affine_reflection
  - Langlands.RealCoveringGroups.JointCompactTypeSubquotientsEquivalent
  - Langlands.RealCoveringGroups.JointCompactTypeSubquotientsEquivalent.refl
  - Langlands.RealCoveringGroups.JointCompactTypeSubquotientsEquivalent.symm
  - Langlands.RealCoveringGroups.JointCompactTypeSubquotientsEquivalent.trans
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_of_mem_closure
  - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
  - Langlands.RealCoveringGroups.originalComplexInducingParameterAction
  - Langlands.RealCoveringGroups.originalComplexInducingParameterAction_reflection
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_of_simple_reflections
  - Langlands.RealCoveringGroups.exists_equiv_original_genuine_simple_root_subquotients
  - Langlands.RealCoveringGroups.exists_original_geometric_genuine_inducing_data
  - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_subquotients_of_simple_reflection
verification:
  alignment: pending
---

# Reflection of compact-type coefficients in an affine family

**Proposition.** Let $`K`$ be compact, let $`(\mu,U)`$ be an irreducible
smooth finite-dimensional representation of $`K`$, and let $`(\rho,V)`$
be a smooth locally finite representation of $`K`$ in which $`\mu`$ has
multiplicity one. Let $`i:U\to V`$ and $`p:V\to U`$ be $`K`$-homomorphisms
with $`pi=1_U`$. Suppose that the complex Lie actions $`d_z`$ on $`V`$
depend affinely on $`z\in\mathbb C`$. If for every $`n\geq0`$ a joint
intertwiner from $`(\rho,d_{2n+1})`$ to $`(\rho,d_{-2n-1})`$ acts by a
nonzero scalar on $`i(U)`$, then for every word $`a`$ in the compact and
Lie actions and every $`u\in U`$,

$$
p\bigl(a_z i(u)\bigr)=p\bigl(a_{-z}i(u)\bigr).
$$

Here $`a_z`$ denotes evaluation of the word in $`(\rho,d_z)`$.

**Proof.** A $`K`$-homomorphism $`L:V\to U`$ that vanishes on $`i(U)`$
must be zero. Otherwise $`L`$ is surjective by irreducibility, so
[[node:unitary_shimura.smooth_locally_finite_intertwiner_lifting|compact exactness]]
gives a $`K`$-equivariant lift of $`1_U`$ through $`L`$. Multiplicity one
forces the lift to be a scalar multiple of $`i`$, a contradiction.
Consequently, if $`T`$ is a joint intertwiner with $`Ti=ci`$, then
$`pT=cp`$. Applying $`T`$ to $`a_zi(u)`$ gives the claimed coefficient
identity at each $`z=2n+1`$. Every scalar evaluation of the coefficient
is a polynomial in $`z`$ by affine dependence of the Lie generators.
The identity theorem for polynomials gives the assertion. $`\square`$

In the compact realization induced from $`\mu|_M`$, let
$`i(u)(k)=\mu(k)u`$. Evaluation at $`1`$ gives $`i(u)(1)=u`$, and right
translation gives $`i(\mu(k)u)=\rho(k)i(u)`$. Hence $`i`$ is an injective
$`K`$-homomorphism. By complete reducibility, $`i(U)`$ admits a
$`K`$-stable complement. Extending $`i^{-1}`$ by zero on this complement
gives a retraction $`p`$. The preceding proof shows that any two such
retractions coincide.

If a simple joint subquotient contains $`\mu`$, compact exactness lifts
the copy of $`\mu`$ to the numerator of the subquotient. Multiplicity
one forces the kernel of the quotient map to have no copy of $`\mu`$.
Consequently, the projection $`p`$ descends on the numerator and
computes the same coefficients on the simple subquotient. Applying
any linear functional on $`U`$ which is $`1`$ on a fixed nonzero vector
of $`U`$ gives scalar coefficients on a cyclic vector of that
subquotient. Equality of these scalar coefficients identifies
the annihilators of the cyclic vectors and gives an isomorphism
of the joint subquotients at $`z`$ and $`-z`$, under the stated
intertwining hypothesis.

The derivative of the normalized left covariance is scalar for
every finite-dimensional inducing representation of the discrete
Cartan factor. Indeed, the Cartan factor of an inducing element
is locally constant near the identity. Differentiation of left
covariance therefore gives only the derivative of the normalized
exponential character.

Literal restriction to $`K`$ identifies all normalized inductions from the
same discrete Cartan representation with a common compact representation.
On this space the Lie algebra action depends affinely on every complex
parameter line. The finite Cartan action in the inverse restriction
formula is locally constant, and the split logarithm vanishes at points
of $`K`$. Thus differentiation of the normalized exponential accounts for
the entire parameter dependence. The coefficient comparison therefore
identifies the original simple subquotients once the joint intertwiners
at the positive odd parameters have been supplied.

If the distinguished constituent exists at each parameter, a joint
isomorphism at each generator of a subgroup of parameter transformations
gives a joint isomorphism at every element of the subgroup. This follows
by composing the isomorphisms through the distinguished constituents at
the intermediate parameters and using their inverses for inverse
transformations.

The earlier Lean edition contains supporting arguments in [`JointDistinguishedSubquotientEquivalence.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/JointDistinguishedSubquotientEquivalence.lean).
