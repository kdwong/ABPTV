# Algebraic Harish-Chandra modules

The library [HarishChandra](LanglandsLean/RepresentationTheory/HarishChandra.lean)
can be built separately from this directory with `lake build HarishChandra`.
The following import includes the general theory.

```lean
import LanglandsLean.RepresentationTheory.HarishChandra
open Langlands.RealCoveringGroups Langlands.HarishChandra
```

The first namespace contains the definitions of a pair, its actions and
their finiteness conditions. The second contains the categories and
constructions below. The library uses Mathlib and the algebraic results
on universal enveloping algebras in the vendored Lie theory library.
It imports no result of the paper and requires no choice of a real group.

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
A [pair](LanglandsLean/RepresentationTheory/RealCoveringGroups/HarishChandraModules.lean)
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
| Simultaneous intertwiners and bilinear composition | [`Hom`, `mkHom`, `composition`](LanglandsLean/RepresentationTheory/HarishChandra/Hom.lean), [`homEquiv`](LanglandsLean/RepresentationTheory/HarishChandra/Category.lean) | [Morphisms](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Stable subspaces and quotient modules | [`stable`, `GK.submodule`, `GK.quotient`, `GK.inclusion`, `GK.projection`](LanglandsLean/RepresentationTheory/HarishChandra/Subquotient.lean) | [Induced actions](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| The abelian category of all algebraic modules | [`GK.underlying`, `GK.nullspaceIsKernel`, `GK.quotientRangeIsCokernel`](LanglandsLean/RepresentationTheory/HarishChandra/Exact.lean) | [Kernels and cokernels](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Arbitrary small direct sums | [`HasCoproducts (GK P)`](LanglandsLean/RepresentationTheory/HarishChandra/Category.lean) | [Coproducts](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Diagonal tensor products | [`diagonal_tmul`, `tensor`](LanglandsLean/RepresentationTheory/HarishChandra/Tensor.lean) | [Tensor products](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/tensor_dual.md) |
| The $`K`$-finite part of the algebraic dual | [`rational_dual`](LanglandsLean/RepresentationTheory/HarishChandra/FinitePart.lean), [`dual_stable`, `contragredient`](LanglandsLean/RepresentationTheory/HarishChandra/Contragredient.lean) | [Contragredients](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/tensor_dual.md) |
| Isotypic direct sum for the whole group $`K`$ | [`isotypic_decomposition`, `finite_component`](LanglandsLean/RepresentationTheory/HarishChandra/Isotypic.lean) | [Isotypic components](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/isotypic.md) |
| Compatibility with $`U(\mathfrak g)`$ | [`Hom.enveloping`, `enveloping_covariance`](LanglandsLean/RepresentationTheory/HarishChandra/Hom.lean), [`intertwines_of_generators`](LanglandsLean/RepresentationTheory/HarishChandra/Enveloping.lean) | [Enveloping algebra](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/pair_category.md) |
| Rational modules and right $`A`$-comodules in arbitrary dimension | [`coactionOf`, `evaluation`, `comoduleEquivalence`](LanglandsLean/RepresentationTheory/HarishChandra/Comodules.lean), [`comoduleHomEquiv`](LanglandsLean/RepresentationTheory/RealCoveringGroups/RationalRestriction.lean) | [Equivalence of categories](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/rational_comodules.md) |
| The Serre subcategory of Harish-Chandra modules | [`enveloping_noetherian`](LanglandsLean/RepresentationTheory/HarishChandra/Noetherian.lean), [`harishChandra_iff_of_shortExact`, `joint_isomorphic_iff`](LanglandsLean/RepresentationTheory/HarishChandra/Serre.lean) | [Subobjects, quotients and extensions](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/serre.md) |

**Remark.** Direct sums, tensor products and contragredients above are
constructions in the category of all algebraic modules. The Serre property
concerns a short exact sequence of such modules. The middle term is a
Harish-Chandra module if and only if both end terms are Harish-Chandra
modules. The isotypic decomposition is a decomposition as a $`K`$-module.
The action of $`\mathfrak g`$ need not preserve its summands.

## Application to simple quotients

The [multiplicity criterion](../docs/knowledge/nodes/RepresentationTheory.HarishChandra/simple_quotients.md)
in [`equiv_of_multiplicity`](LanglandsLean/RepresentationTheory/HarishChandra/SimpleQuotients.lean)
applies to joint quotients of a module semisimple for the group action.
In the [induced module argument](LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactLieInducedUniqueness.lean),
a fixed intertwiner from the distinguished type survives both quotient
maps. The images of any other intertwiner under the two quotient maps
are the same scalar multiples of the respective images of the fixed
intertwiner. The criterion identifies the two kernels and hence the
two simple quotients, with both actions.
