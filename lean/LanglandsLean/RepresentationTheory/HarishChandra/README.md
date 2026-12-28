# Harish-Chandra modules

The [catalogue of formalized properties](../../../HarishChandra/README.md)
gives the hypotheses and conclusions of the principal theorems.
The [library guide](../../../HarishChandra.md) lists the corresponding
Lean declarations. The general entry point is
[`LanglandsLean.RepresentationTheory.HarishChandra`](../HarishChandra.lean).
The [standard intertwining operators](StandardModules/StandardOperators.lean)
also have a separate entry point. Declaration names are unchanged. In
particular, several general results retain the namespace
`Langlands.RealCoveringGroups`.

## Pairs and representations

| Subject | Where to begin |
| --- | --- |
| Algebraic pairs and modules | [Definitions](Modules/HarishChandraModules.lean), [morphisms](Modules/Hom.lean), [category](Modules/Category.lean), [exact sequences](Modules/Exact.lean), [Serre property](Modules/Serre.lean) |
| Rational representations | [Actions and coactions](RationalRepresentations/RationalRestriction.lean), [comodules](RationalRepresentations/Comodules.lean), [algebraic groups](AlgebraicGroups/) |
| Compact types | [Isotypic decomposition](KTypes/Isotypic.lean), [evaluation on multiplicity spaces](KTypes/IsotypicEvaluation.lean), [normalizer correspondence](KTypes/NormalizerCorrespondence.lean) |
| Joint actions | [Equivalence](Modules/JointActionEquivalence.lean), [change of parameters](Modules/JointActionReparametrization.lean), [recognition](Modules/JointSubquotientRecognition.lean) and [descent](Modules/JointSubquotientDescent.lean) of simple subquotients |
| Tensor products and duals | [Diagonal actions](TensorProducts/Tensor.lean), [irreducibility](TensorProducts/PiTensorProductIrreducibility.lean), [contragredients](Duality/Contragredient.lean) |
| Hermitian forms | [Invariant forms](HermitianForms/InvariantHermitianForms.lean), [finite-index restriction](HermitianForms/FiniteIndexUnitarity.lean), [tensor products](TensorProducts/PiTensorProductUnitarity.lean), [complementary series](HermitianForms/ComplementarySeries.lean) |
| Enveloping algebras | [Actions](EnvelopingAlgebras/Enveloping.lean), [filtrations](Filtrations/), [finiteness](Finiteness/), [highest weights and Verma modules](HighestWeights/DominantVermaQuotient.lean) |

## Central characters of groups

A [central character](CentralCharacters/GroupCentralCharacter.lean) of
a complex representation of a group $`G`$ is a homomorphism
$`\chi:Z(G)\to\mathbb C^\times`$ such that each $`z\in Z(G)`$ acts by
$`\chi(z)`$. See [existence and uniqueness](CentralCharacters/CentralCharacterExistence.lean)
for irreducible finite-dimensional representations. When $`Z(G)`$ has
finite index, see also [complete reducibility for a fixed central
character](CentralCharacters/Semisimplicity.lean) and
[finite-dimensionality of irreducible representations with a central
character](CentralCharacters/FiniteDimension.lean).

## The centre and infinitesimal characters

The [definition](InfinitesimalCharacters/InfinitesimalCharacters.lean)
specifies the scalar action of the centre of the universal enveloping
algebra. Two existence assertions have different hypotheses.

* [Algebraic pairs](InfinitesimalCharacters/HarishChandraCenter.lean#L89).
  For a simple Harish-Chandra module, `IsHarishChandraModule.exists_infinitesimalCharacter`
  assumes that the action of the centre commutes with the group action.
* [Connected compact real forms](InfinitesimalCharacters/IrreducibleHarishChandraCharacter.lean#L78).
  The [commutation lemma](InfinitesimalCharacters/IrreducibleHarishChandraCharacter.lean#L32)
  establishes the required equivariance in this setting.

For a finite-dimensional complex semisimple Lie algebra, the proof of
the Harish-Chandra isomorphism is distributed among the following results.

1. [Existence and uniqueness of the opposite projection](HarishChandraIsomorphism/OneSidedHarishChandraProjection.lean#L299).
2. [Injectivity on the centre](HarishChandraIsomorphism/HarishChandraProjectionInjectivity.lean#L82).
3. [Weyl-invariant image of the shifted projection and separation of shifted orbits](HarishChandraIsomorphism/HomogeneousChevalleyLifting.lean#L202).

See also [evaluation on the complex Cartan](InfinitesimalCharacters/HarishChandraCharacterEvaluation.lean),
[real inducing parameters](InfinitesimalCharacters/NormalizedParameterEvaluation.lean)
and [the Weyl orbit criterion](InfinitesimalCharacters/OriginalNormalizedParameterOrbit.lean).

## Induction and intertwining operators

| Subject | Where to begin |
| --- | --- |
| Compact Lie induction | [Induced module](Induction/CompactLieInducedModule.lean), [PBW filtration](Induction/CompactLieInducedPBW.lean), [central generation](Induction/CompactLieInducedCentralGeneration.lean), [uniqueness](Induction/CompactLieInducedUniqueness.lean) |
| Parabolic induction | [Parabolics](Parabolics/), [normalized induction](Induction/NormalizedInduction.lean), [compact realization](CompactPicture/), [principal-series subquotients](Induction/PrincipalSeriesHarishChandra.lean) |
| Normalized principal series | [Rational action](Induction/PrincipalSeriesHarishChandra.lean#L72), [finite generation](Induction/PrincipalSeriesHarishChandra.lean#L87), [simple subquotients](Induction/PrincipalSeriesHarishChandra.lean#L109), [central action](InfinitesimalCharacters/CentralEvaluationPropagation.lean), [detection of unitarity](HermitianForms/PrincipalSeriesUnitarityDetection.lean) |
| Standard modules | [General case](StandardModules/StandardModules.lean), [algebraic criterion](StandardModules/AlgebraicStandardModules.lean), [tempered inducing data](StandardModules/TemperedStandardModules.lean) |
| Jacquet modules | [Jacquet modules](JacquetModules/), [Bruhat decomposition](BruhatDecomposition/), [Osborne's lemma](Osborne/), [temperedness](Temperedness/) |
| Intertwining operators | [Standard families](IntertwiningOperators/StandardFamily.lean), [systems](IntertwiningOperators/StandardSystem.lean), [normalization](Normalization/), [integrals](Integrals/) |
| Variation of parameters | [Families](Families/), [specialization](Specialization/), [jets](Jets/), [asymptotics](Asymptotics/), [matrix coefficients](MatrixCoefficients/) |

## Lie theory

* [Root systems](RootSystems/), [Weyl groups](WeylGroups/) and [Cartan decompositions](CartanDecomposition/).
* [Real forms](RealForms/), [compact groups](CompactGroups/) and [Lie groups](LieGroups/).

The [covering-group applications](../RealCoveringGroups/) include the
[genuine constituent](../RealCoveringGroups/NormalizedDistinguishedHarishChandra.lean)
and the [infinitesimal character of a covering inducing family](../RealCoveringGroups/CoveringInducingFamilyCharacter.lean).
