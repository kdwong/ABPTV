# Algebraic Harish-Chandra modules

The [catalogue of formalized properties](HarishChandra/README.md) states
the results for general algebraic modules, admissible modules and
Harish-Chandra modules, with links to the corresponding proofs.

The [subject index](LanglandsLean/RepresentationTheory/HarishChandra/README.md)
lists the source folders and the principal results. It distinguishes
[characters of the group centre](LanglandsLean/RepresentationTheory/HarishChandra/README.md#central-characters-of-groups)
from [infinitesimal characters and the Harish-Chandra isomorphism](LanglandsLean/RepresentationTheory/HarishChandra/README.md#the-centre-and-infinitesimal-characters).

The library [HarishChandra](LanglandsLean/RepresentationTheory/HarishChandra.lean)
can be built separately from this directory with `lake build HarishChandra`.
The following import includes the general theory.

```lean
import LanglandsLean.RepresentationTheory.HarishChandra
open Langlands.RealCoveringGroups Langlands.HarishChandra
```

The first namespace retains the definitions of a pair, its actions and
their finiteness conditions. The second contains the categories and
constructions below. The algebraic definitions require no choice of a
real group. The results on compact real forms and smooth induction
use the stated Lie group hypotheses. The library uses Mathlib and
the vendored Lie theory library.

## Use in another Lean project

The [separate Lake package](HarishChandra/lakefile.toml) uses the same source
files. It requires Mathlib and the vendored Lie theory library. A Lean 4.33.0
project may include it with the following entry in `lakefile.toml`.

```toml
[[require]]
name = "harishChandra"
git = "https://github.com/kdwong/ABPTV.git"
rev = "main"
subDir = "lean/HarishChandra"
```

The import above is sufficient. The [manifest](HarishChandra/lake-manifest.json)
specifies the revisions of the dependencies.

## Definitions

**Harish-Chandra pair.** Let $`K`$ be a complex reductive algebraic group,
possibly disconnected. Put $`A=\mathbb C[K]`$ and $`\mathfrak k=\mathrm{Lie}(K)`$.
A [pair](LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean)
$`P=(\mathfrak g,K,\iota,\mathrm{Ad})`$ consists of a finite-dimensional
complex Lie algebra $`\mathfrak g`$, a Lie algebra embedding
$`\iota:\mathfrak k\hookrightarrow\mathfrak g`$ and a rational action of $`K`$
by Lie algebra automorphisms of $`\mathfrak g`$. The map $`\iota`$ is
$`K`$-equivariant for the adjoint action on $`\mathfrak k`$, and
$`d\mathrm{Ad}(Y)X=[\iota(Y),X]`$ for all $`Y\in\mathfrak k`$ and
$`X\in\mathfrak g`$. Reductivity is expressed by complete reducibility of
finite-dimensional rational representations.

**Algebraic module.** A $`K`$-action is rational when each vector belongs to
a finite-dimensional invariant subspace and every matrix coefficient is
regular. For its right coaction $`\delta:V\to V\otimes A`$, the differential
is $`d\rho(Y)=(1_V\otimes Y)\delta`$, where $`Y`$ acts as a derivation at the
counit. A module for $`P`$ consists of a complex vector space $`V`$, a rational
action $`\rho`$ of $`K`$ and a complex Lie action $`\sigma`$ of $`\mathfrak g`$ with

$$
\rho(k)\sigma(X)v=\sigma(\mathrm{Ad}(k)X)\rho(k)v,\qquad
d\rho(Y)v=\sigma(\iota(Y))v
$$

for all $`k\in K`$, $`X\in\mathfrak g`$, $`Y\in\mathfrak k`$ and $`v\in V`$.
This is `IsGKModule P ρ σ`. The object determined by a proof $`h`$ of
these conditions is `ofActions h` in `GK P`.

**Harish-Chandra module.** Let $`U(\mathfrak g)`$ denote the universal
enveloping algebra. A module for $`P`$ is admissible if
$`\mathrm{Hom}_K(\tau,V)`$ is finite dimensional for every irreducible
finite-dimensional rational $`K`$-module $`\tau`$. A Harish-Chandra module
is an admissible module finitely generated over $`U(\mathfrak g)`$.
This is `IsHarishChandraModule P ρ σ`. For a proof $`h`$ of these
conditions, `ofHarishChandra h` is the corresponding object in `HC P`.

## Results and proofs

| Construction | Principal Lean declarations | Mathematical details |
| --- | --- | --- |
| Simultaneous intertwiners and bilinear composition | [`Hom`, `mkHom`, `composition`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Hom.lean), [`homEquiv`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Category.lean) | [Morphisms](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Stable subspaces and quotient modules | [`stable`, `GK.submodule`, `GK.quotient`, `GK.inclusion`, `GK.projection`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Subquotient.lean) | [Induced actions](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| The abelian category of all algebraic modules | [`GK.underlying`, `GK.nullspaceIsKernel`, `GK.quotientRangeIsCokernel`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Exact.lean) | [Kernels and cokernels](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Arbitrary small direct sums | [`HasCoproducts (GK P)`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Category.lean) | [Coproducts](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Diagonal tensor products | [`diagonal_tmul`, `tensor`](LanglandsLean/RepresentationTheory/HarishChandra/TensorProducts/Tensor.lean) | [Tensor products](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/tensor_dual.md) |
| The $`K`$-finite part of the algebraic dual | [`rational_dual`](LanglandsLean/RepresentationTheory/HarishChandra/Duality/FinitePart.lean), [`dual_stable`, `contragredient`](LanglandsLean/RepresentationTheory/HarishChandra/Duality/Contragredient.lean) | [Contragredients](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/tensor_dual.md) |
| Isotypic direct sum for the whole group $`K`$ | [`isotypic_decomposition`, `finite_component`](LanglandsLean/RepresentationTheory/HarishChandra/KTypes/Isotypic.lean) | [Isotypic components](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/isotypic.md) |
| Compatibility with $`U(\mathfrak g)`$ | [`Hom.enveloping`, `enveloping_covariance`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Hom.lean), [`intertwines_of_generators`](LanglandsLean/RepresentationTheory/HarishChandra/EnvelopingAlgebras/Enveloping.lean) | [Enveloping algebra](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Rational modules and right $`A`$-comodules in arbitrary dimension | [`coactionOf`, `evaluation`, `comoduleEquivalence`](LanglandsLean/RepresentationTheory/HarishChandra/RationalRepresentations/Comodules.lean), [`comoduleHomEquiv`](LanglandsLean/RepresentationTheory/HarishChandra/RationalRepresentations/RationalRestriction.lean) | [Equivalence of categories](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/rational_comodules.md) |
| The Serre subcategory of Harish-Chandra modules | [`enveloping_noetherian`](LanglandsLean/RepresentationTheory/HarishChandra/EnvelopingAlgebras/Noetherian.lean), [`harishChandra_iff_of_shortExact`, `joint_isomorphic_iff`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/Serre.lean) | [Subobjects, quotients and extensions](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/serre.md) |

**Remark.** Direct sums, tensor products and contragredients above are
constructions in the category of all algebraic modules. The Serre property
concerns a short exact sequence of such modules. The middle term is a
Harish-Chandra module if and only if both end terms are Harish-Chandra
modules. The isotypic decomposition is a decomposition as a $`K`$-module.
The action of $`\mathfrak g`$ need not preserve its summands.

## Application to simple quotients

The [multiplicity criterion](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/simple_quotients.md)
in [`equiv_of_multiplicity`](LanglandsLean/RepresentationTheory/HarishChandra/Modules/SimpleQuotients.lean)
applies to joint quotients of a module semisimple for the group action.
In the [induced module argument](LanglandsLean/RepresentationTheory/HarishChandra/Induction/CompactLieInducedUniqueness.lean),
a fixed intertwiner from the distinguished type survives both quotient
maps. The images of any other intertwiner under the two quotient maps
are the same scalar multiples of the respective images of the fixed
intertwiner. The criterion identifies the two kernels and hence the
two simple quotients, with both actions.

## Standard modules

For the results on standard intertwining operators, import

```lean
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardOperators
```

For a real parabolic subgroup $`P=MAN`$ let $`E`$ be an irreducible
tempered module of $`M`$ and take $`\mathrm{Re}\nu`$ strictly
positive on the coroots in the nilradical. The inducing module
may have arbitrary compact types. See [Standard intertwining
operators](StandardModules.md) for the hypotheses on the groups,
the proofs of the image theorem and the distinction between
a rational identity of operators and specialization at a parameter.

| Subject | Declaration |
| --- | --- |
| Normalized induction and Frobenius reciprocity | [`induction`](LanglandsLean/RepresentationTheory/HarishChandra/Induction/NormalizedInduction.lean) |
| Realization on regular compact sections | [`IsCompactFamily`](LanglandsLean/RepresentationTheory/HarishChandra/CompactPicture/IsCompactFamily.lean) |
| The compact pairing with the finite contragredient | [`canonical_dual`](LanglandsLean/RepresentationTheory/HarishChandra/Duality/CanonicalDual.lean) |
| Evaluation in stages for varying characters | [`IsCompactFamily.stages`](LanglandsLean/RepresentationTheory/HarishChandra/Induction/FamilyStages.lean) |
| Opposite nilradicals and the half traces | [`Opposite`](LanglandsLean/RepresentationTheory/HarishChandra/Parabolics/ParabolicSplitting.lean) |
| The ordinary exponent criterion for the head | [`ordinary_head`](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/OrdinaryHead.lean) |
| The long image by Jacquet duality | [`jacquet_comparison`](LanglandsLean/RepresentationTheory/HarishChandra/JacquetModules/JacquetComparison.lean) |
| The long image by a dualizing automorphism | [`dualizing_induction`](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/DualizingInduction.lean) |
| Formal morphisms at infinity | [`IsCompactFamily.formal_opposite`](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/FormalOpposite.lean) |
| A line of regular specializations | [`IsCompactFamily.opposite_line`](LanglandsLean/RepresentationTheory/HarishChandra/Families/GradingLine.lean) |
| The common rational normalization | [`IsLineSpecialization.rational_cocycle`](LanglandsLean/RepresentationTheory/HarishChandra/Normalization/RationalCocycle.lean) |
| Regularity in several variables | [`standard_family`](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/StandardFamily.lean) |
| A normalized system on all increasing intervals | [`IsStandardSystem`](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/StandardSystem.lean) |
| Nonvanishing of products across distinct walls | [`IsWallProduct.nonzero`](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/WallNonzero.lean) |
| Comparison with a continuous normalization | [`IsStandardSystem.compare_continuous`](LanglandsLean/RepresentationTheory/HarishChandra/Normalization/SystemLimits.lean) |
| Relative chambers and admissible Weyl elements | [`weylChambers`](LanglandsLean/RepresentationTheory/HarishChandra/WeylGroups/WeylChambers.lean) |
| Reduced Weyl products and changes of realization | [`transported_weyl_product`](LanglandsLean/RepresentationTheory/HarishChandra/IntertwiningOperators/WeylProducts.lean) |
| Long image and products from ordinary exponents | [`standard_modules`](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/StandardModules.lean) |
| The ordinary tempered criterion on the Levi | [`tempered_standard_modules`](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/TemperedStandardModules.lean) |
| Reduction to minimal Jacquet modules | [`minimal_standard_modules`](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/MinimalStandardModules.lean) |

The [image of the convergent integral](LanglandsLean/RepresentationTheory/HarishChandra/StandardModules/PositiveStandardModule.lean)
uses scalar analytic hypotheses. The algebraic theorems in
Sections 18, 19 and 21 of [Standard intertwining operators](StandardModules.md)
construct the operators from normalized induction, including
their common rational normalization. Theorem 21.5 uses the two
minimal Bruhat expansions and minimal Jacquet pairings. In each
case the parabolic splittings, the grading and wall conditions,
and the stated finite generation assumptions must be verified
for the group under consideration. No ordinary exponent estimate
is needed at an intermediate chamber.
