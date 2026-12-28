# Formalized properties of algebraic $`(\mathfrak g,K)`$-modules

[Subject index](../LanglandsLean/RepresentationTheory/HarishChandra/README.md) · [Definitions and Lean declarations](../HarishChandra.md) · [Import instructions](../HarishChandra.md#use-in-another-lean-project)

The [standalone library](lakefile.toml) and ABPTV share the same Lean
sources. The twenty entries below state the principal results and link
to their proofs. The [supporting entries awaiting review](../../docs/knowledge/staged/RepresentationTheory.HarishChandra/)
retain their individual review status.

- [Algebraic modules](#algebraic-modules) (1–5)
- [Admissibility, finite generation and irreducibility](#admissibility-finite-generation-and-irreducibility) (6–10)
- [Contragredients](#contragredients) (11–14)
- [Infinitesimal characters and the Harish-Chandra isomorphism](#infinitesimal-characters-and-the-harish-chandra-isomorphism) (15–18)
- [Induced modules and intertwining operators](#induced-modules-and-intertwining-operators) (19–20)

## Definitions

Fix a [Harish-Chandra pair](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean).
Here $`K`$ is a possibly disconnected complex reductive algebraic group,
$`\mathfrak k=\mathrm{Lie}(K)`$, and $`\mathfrak g`$ is a finite-dimensional
complex Lie algebra. The pair includes an algebraic action $`\mathrm{Ad}`$
of $`K`$ by Lie automorphisms and a $`K`$-equivariant Lie embedding
$`\iota:\mathfrak k\hookrightarrow\mathfrak g`$ satisfying
$`d\mathrm{Ad}(Y)X=[\iota(Y),X]`$.

An **algebraic module** is a complex vector space $`V`$ with a rational
$`K`$-action $`\rho`$ and a Lie algebra action $`\sigma`$ such that, for
all $`k\in K`$, $`X\in\mathfrak g`$ and $`Y\in\mathfrak k`$,

$$
\rho(k)\sigma(X)\rho(k)^{-1}=\sigma(\mathrm{Ad}(k)X),
\qquad d\rho(Y)=\sigma(\iota(Y)).
$$

Write $`U=U(\mathfrak g)`$. A **$`K`$-type** is an irreducible
finite-dimensional rational representation of $`K`$. A module $`V`$ is
**admissible** if $`\dim_{\mathbb C}\mathrm{Hom}_K(\tau,V)<\infty`$ for
every $`K`$-type $`\tau`$. A **Harish-Chandra module** is an admissible
module finitely generated over $`U`$. A submodule is stable under both
actions. An irreducible module is nonzero and has no nonzero proper submodule.

## Algebraic modules

1. **Rational actions and coactions.** In arbitrary dimension, a rational
   action of $`K`$ determines a unique right $`\mathbb C[K]`$-coaction
   inducing it. Evaluation at the points of $`K`$ gives the inverse
   correspondence. The [intertwining maps](../LanglandsLean/RepresentationTheory/HarishChandra/RationalRepresentations/RationalRestriction.lean)
   are the same linear maps on both sides, giving an
   [equivalence of categories](../LanglandsLean/RepresentationTheory/HarishChandra/RationalRepresentations/Comodules.lean).
2. **Morphisms and exactness.** The [morphisms](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/Hom.lean)
   are the linear maps intertwining both actions. Composition is bilinear.
   The category is [abelian](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/Category.lean#L130). [Kernels and cokernels](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/Exact.lean#L59) are the ordinary
   nullspaces and the [quotients](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/Subquotient.lean)
   by the images, respectively, with the induced actions.
3. **Sums and tensors.** The category admits [arbitrary small direct sums](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/Category.lean).
   On the [tensor product](../LanglandsLean/RepresentationTheory/HarishChandra/TensorProducts/Tensor.lean), $`K`$ acts
   diagonally and $`X\in\mathfrak g`$ acts by $`X\otimes 1+1\otimes X`$.
   These assertions concern the category of all algebraic modules.
4. **Enveloping algebra.** The action extends to $`U`$, with
   $`\rho(k)(uv)=(\mathrm{Ad}(k)u)\rho(k)v`$ for $`k\in K`$, $`u\in U`$
   and $`v\in V`$. A Lie intertwiner [intertwines the extended actions](../LanglandsLean/RepresentationTheory/HarishChandra/EnvelopingAlgebras/Enveloping.lean).
5. **Isotypic decomposition.** As a rational $`K`$-module,
   $`V=\bigoplus_{\tau}V[\tau]`$, where $`V[\tau]`$ is the sum of the
   copies of $`\tau`$.
   For admissible $`V`$, every [isotypic component](../LanglandsLean/RepresentationTheory/HarishChandra/KTypes/Isotypic.lean)
   is finite-dimensional.
   For a finite-dimensional semisimple module $`E`$ isotypic of type
   $`\tau`$, the [dimension formula](../LanglandsLean/RepresentationTheory/HarishChandra/KTypes/IsotypicEvaluation.lean#L35)
   gives $`\dim E=\dim\mathrm{Hom}_K(\tau,E)\dim\tau`$.

## Admissibility, finite generation and irreducibility

6. **Serre property.** In every short exact sequence of algebraic modules
   $`0\to A\to B\to C\to 0`$, the middle term is Harish-Chandra if and
   only if both end terms are. Thus Harish-Chandra modules form an
   [abelian full subcategory](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/Serre.lean#L134) closed under
   subobjects, quotients and extensions.
7. **Finite multiplicities.** If $`W`$ is admissible and $`E`$ is a
   finite-dimensional rational $`K`$-module, then both
   [$`\mathrm{Hom}_K(E,W)`$](../LanglandsLean/RepresentationTheory/HarishChandra/KTypes/FiniteMultiplicity.lean#L45)
   and [$`\mathrm{Hom}_K(W,E)`$](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/DualAdmissible.lean#L24)
   are finite-dimensional.
8. **Finiteness of morphism spaces.** If $`V`$ is finitely generated over
   $`U`$ and $`W`$ is admissible, then
   [the space of simultaneous intertwiners](../LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/FiniteHom.lean#L27)
   $`\mathrm{Hom}_{\mathfrak g,K}(V,W)`$ is finite-dimensional.
9. **Irreducibility and Schur's lemma.** For irreducible algebraic modules,
   [admissibility suffices](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean#L249)
   for the Harish-Chandra property. Every endomorphism of an irreducible
   admissible module [acts by a scalar](../LanglandsLean/RepresentationTheory/HarishChandra/Modules/AdmissibleCommutant.lean#L23).
10. **Chain conditions.** For admissible $`V`$, finite generation over
    $`U`$ is equivalent to the ascending chain condition on submodules.
    See the [forward implication](../LanglandsLean/RepresentationTheory/HarishChandra/Finiteness/JointChains.lean#L19)
    and its [converse](../LanglandsLean/RepresentationTheory/HarishChandra/Finiteness/JointGeneration.lean#L25).

## Contragredients

Let $`V^\vee`$ be the subspace of $`V^*`$ consisting of the functionals
whose $`K`$-translates span a finite-dimensional space.

11. **Dual actions.** The contragredient actions preserve $`V^\vee`$
    and make it an [algebraic module](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/Contragredient.lean#L65).
12. **Separation and extension.** If $`S\subseteq V`$ is a submodule and
    $`v\notin S`$, some $`f\in V^\vee`$ [annihilates $`S`$](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/DualSeparation.lean#L37)
    and satisfies $`f(v)\ne 0`$. The [restriction map](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/DualRestriction.lean#L35)
    $`V^\vee\to S^\vee`$ is surjective.
13. **Biduality.** If $`V`$ is admissible, so is
    [its contragredient](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/DualAdmissible.lean#L49), and
    [evaluation](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/BidualEvaluation.lean#L27) gives an isomorphism
    $`V\simeq V^{\vee\vee}`$. If $`V`$ is also irreducible, then
    [$`V^\vee`$ is irreducible](../LanglandsLean/RepresentationTheory/HarishChandra/Duality/DualSimplicity.lean#L44).
14. **Descending chains.** If $`V^\vee`$ is finitely generated over
    $`U`$, then $`V`$ satisfies the [descending chain condition](../LanglandsLean/RepresentationTheory/HarishChandra/Finiteness/JointChains.lean#L46)
    on submodules.

## Infinitesimal characters and the Harish-Chandra isomorphism

An [infinitesimal character](../LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/InfinitesimalCharacters.lean)
of $`V`$ is a complex algebra homomorphism $`\chi:Z(U)\to\mathbb C`$ such
that $`zv=\chi(z)v`$ for every $`z\in Z(U)`$ and $`v\in V`$.

15. **Existence for algebraic pairs.** An irreducible Harish-Chandra
    module has an [infinitesimal character](../LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/HarishChandraCenter.lean#L89)
    if the action of every element of $`Z(U)`$ commutes with $`K`$.
    This commutation is a hypothesis for a general, possibly disconnected pair.
16. **Connected compact real form.** For a complexified pair arising
    from a connected compact real form, the library proves the
    [commutation assertion](../LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/IrreducibleHarishChandraCharacter.lean#L32)
    and hence [existence for every irreducible Harish-Chandra module](../LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/IrreducibleHarishChandraCharacter.lean#L78)
    in this setting.

For the next two results suppose that the Killing form of $`\mathfrak g`$
is nondegenerate. Fix a Cartan subalgebra $`\mathfrak h`$ and
$`H\in\mathfrak h`$ such that $`\mathrm{Re}\,\alpha(H)\ne 0`$ for every
root. Let $`\rho_+`$ be half the sum of the roots with
$`\mathrm{Re}\,\alpha(H)>0`$, and let $`W`$ be the Weyl group.

17. **Harish-Chandra isomorphism.** Let $`\mathfrak n_+`$ be the sum of
    the positive root spaces. Identify $`U(\mathfrak h)`$ with its image in
    $`U`$. The opposite projection
    $`p:Z(U)\to U(\mathfrak h)`$ satisfying
    $`z-p(z)\in\mathfrak n_+U`$ for all $`z\in Z(U)`$
    [exists uniquely](../LanglandsLean/RepresentationTheory/HarishChandra/HarishChandraIsomorphism/OneSidedHarishChandraProjection.lean#L299)
    and is [injective](../LanglandsLean/RepresentationTheory/HarishChandra/HarishChandraIsomorphism/HarishChandraProjectionInjectivity.lean#L82).
    After the translation $`X\mapsto X+\rho_+(X)1`$ for $`X\in\mathfrak h`$,
    its [image is exactly $`U(\mathfrak h)^W`$](../LanglandsLean/RepresentationTheory/HarishChandra/HarishChandraIsomorphism/HomogeneousChevalleyLifting.lean#L202).
18. **Parametrization of characters.** Every complex algebra character
    of $`Z(U)`$ is [evaluation of $`p`$](../LanglandsLean/RepresentationTheory/HarishChandra/InfinitesimalCharacters/HarishChandraCharacterEvaluation.lean#L69)
    at some $`\lambda\in\mathfrak h^*`$. Two weights $`\lambda,\mu`$
    give the same character precisely when $`\lambda-\rho_+`$ and
    $`\mu-\rho_+`$ lie in the [same Weyl orbit](../LanglandsLean/RepresentationTheory/HarishChandra/HarishChandraIsomorphism/HomogeneousChevalleyLifting.lean#L202).

## Induced modules and intertwining operators

19. **Normalized principal series.** With the [complexified pair and inducing data](../LanglandsLean/RepresentationTheory/HarishChandra/Induction/PrincipalSeriesHarishChandra.lean#L72)
    of the normalized principal series, the compact action extends
    uniquely to a compatible rational action. If the inducing subgroup
    $`B`$ and compact subgroup $`K_0`$ satisfy $`G=BK_0`$, the whole
    module is Harish-Chandra [if and only if it is finitely generated over $`U`$](../LanglandsLean/RepresentationTheory/HarishChandra/Induction/PrincipalSeriesHarishChandra.lean#L87).
    Under the same factorization [every simple subquotient](../LanglandsLean/RepresentationTheory/HarishChandra/Induction/PrincipalSeriesHarishChandra.lean#L109)
    is Harish-Chandra, even without finite generation of the whole module.
20. **Long intertwining operator.** Under the [standard module hypotheses](../LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/StandardModules.lean#L69),
    including the exponent conditions, finite generation and the
    specified induction data for adjacent chambers, the long operator
    has the largest proper submodule of its source as kernel. Its image
    is irreducible and is the least nonzero submodule of the target.
    It therefore realizes the unique irreducible quotient of the source.
    See [standard intertwining operators](../StandardModules.md) for
    the precise hypotheses and the variants for tempered inducing data.

The [subject index](../LanglandsLean/RepresentationTheory/HarishChandra/README.md)
also lists invariant Hermitian forms, Jacquet modules, highest weights,
Weyl groups and the results on characters of the group centre.
