---
id: harish_chandra.pair_category
title: The abelian category of algebraic pair modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
- harish_chandra.rational_comodules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom
  - LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.Enveloping
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Relations
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Category
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Subquotient
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Exact
  declarations:
  - Langlands.HarishChandra.Hom
  - Langlands.HarishChandra.composition
  - Langlands.HarishChandra.intertwines_of_generators
  - Langlands.HarishChandra.enveloping_covariance
  - Langlands.HarishChandra.GK
  - Langlands.HarishChandra.homEquiv
  - Langlands.HarishChandra.stable
  - Langlands.HarishChandra.GK.submodule
  - Langlands.HarishChandra.GK.quotient
  - Langlands.HarishChandra.GK.nullspaceIsKernel
  - Langlands.HarishChandra.GK.quotientRangeIsCokernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The abelian category of algebraic pair modules

**Definition.** Fix a Harish-Chandra pair \(P=(\mathfrak g,K)\) with structure maps
\(\iota:\operatorname{Lie}(K)\to\mathfrak g\) and \(\operatorname{Ad}\). An object of
\(\mathcal M(P)\) is a complex vector space \(V\) with a rational \(K\)-action
\(\rho_V\) and a complex Lie action \(\sigma_V\) satisfying
\[
 \rho_V(k)\sigma_V(X)=\sigma_V(\operatorname{Ad}(k)X)\rho_V(k),
 \qquad d\rho_V(Y)=\sigma_V(\iota Y)
\]
for all \(k\in K\), \(X\in\mathfrak g\) and \(Y\in\operatorname{Lie}(K)\).
For the corresponding coaction \(\delta_V\), the differential is
\(d\rho_V(Y)=(1\otimes Y)\delta_V\), where \(Y\) acts as a derivation at the counit.
A morphism \(V\to W\) is a complex linear map intertwining both actions.

**Proposition.** The morphisms form complex vector spaces, and composition is bilinear.
Each morphism intertwines the induced actions of \(U(\mathfrak g)\). If
\(\widetilde\sigma_V\) denotes the extension of \(\sigma_V\), then
\[
 \rho_V(k)\widetilde\sigma_V(u)
   =\widetilde\sigma_V(U(\operatorname{Ad}(k))(u))\rho_V(k)
 \quad (u\in U(\mathfrak g)).
\]

**Proof.** The intertwining conditions are linear and preserved by composition.
Equivalently, the maps intertwine the representations of the free monoid on the disjoint
union \(K\sqcup\mathfrak g\), since the condition on a product follows from the conditions
on its factors. The Lie action extends by the universal property of \(U(\mathfrak g)\).
For any two actions of this algebra, the elements whose actions are intertwined by
a specified linear map form a unital subalgebra. It is the whole algebra if it contains
the image of \(\mathfrak g\). Apply this first to a morphism and then to \(\rho_V(k)\)
with the target action composed with \(U(\operatorname{Ad}(k))\). \(\square\)

**Theorem.** The category \(\mathcal M(P)\) is abelian. A submodule is a complex
subspace stable under both actions. Submodules and their quotients carry the induced
actions. For a morphism \(f:V\to W\), the kernel is \(\ker f\) with its inclusion
and the cokernel is \(W/f(V)\) with its projection. Arbitrary small direct sums
exist, with the actions on each summand.

**Proof.** Restriction to a stable subspace and passage to the quotient preserve
local finiteness and regularity of coefficients. For restriction one extends a linear
functional on the subspace, and for a quotient one composes with the projection.
The same operation on the coefficient identities for the differential gives the
induced differential in each case. Covariance follows by restriction or passage
to the quotient. Conversely, the image of an injective morphism is stable under
both actions.

The nullspace and image of \(f\) are stable. The universal factorizations through
the nullspace and through the projection onto \(W/f(V)\) respect both actions by
injectivity of the inclusion and surjectivity of the projection. The canonical
linear isomorphism \(V/\ker f\to f(V)\) intertwines both actions, as does its inverse.

On a direct sum each vector has finite support, so its orbit spans a finite-dimensional
space and its coefficients are finite sums of regular functions. Both compatibility
identities follow on each summand. The linear map induced by a family of morphisms out
of the summands is a morphism, proving the coproduct property. In particular finite
biproducts exist, completing the proof of the abelian category assertion. \(\square\)
