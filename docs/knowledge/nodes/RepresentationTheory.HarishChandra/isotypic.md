---
id: harish_chandra.isotypic
title: Isotypic components and admissibility
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.Admissible
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.Isotypic
  declarations:
  - Langlands.HarishChandra.isotypic_decomposition
  - Langlands.HarishChandra.finite_component
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Isotypic components and admissibility

**Definition.** Let \(K\) be a possibly disconnected complex reductive algebraic group
and \(V\) a rational \(K\)-module. For a simple finite-dimensional rational \(K\)-module
\(\tau\), the isotypic component \(V[\tau]\) is the sum of all submodules isomorphic
to \(\tau\). The module \(V\) is admissible if every \(\operatorname{Hom}_K(\tau,V)\)
is finite dimensional.

**Theorem.** The space \(V\) is the internal direct sum of its distinct nonzero isotypic
components. If \(V\) is admissible, each such component is finite dimensional.

**Proof.** Every vector lies in a finite-dimensional rational \(K\)-submodule. Such
submodules are completely reducible by reductivity in characteristic zero. Hence \(V\)
is a sum of simple modules, and each simple submodule is finite dimensional since the
orbit of any of its nonzero vectors spans it. By the isotypic decomposition of a
semisimple module over the group algebra, the sum over distinct isomorphism classes
is direct. For each \(\tau\), the image of
\[
 \operatorname{Hom}_K(\tau,V)\otimes_{\mathbb C}\tau\longrightarrow V,
 \qquad f\otimes x\longmapsto f(x),
\]
is \(V[\tau]\), since every nonzero intertwiner out of \(\tau\) is injective. The
source is finite dimensional under the admissibility hypothesis. \(\square\)
