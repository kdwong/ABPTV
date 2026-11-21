---
id: unitary_shimura.pseudospherical_extension_on_split_cartan
title: Pseudospherical compact extension on the original split Cartan
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.normalized_family_on_split_cartan
- unitary_shimura.pseudospherical_cartan_compact_extension
- unitary_shimura.pseudospherical_restriction_classes
- unitary_shimura.real_lie_simplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedFamilyOnSplitCartan
  declarations:
  - Langlands.RealCoveringGroups.exists_pseudospherical_extension_on_splitCartan
  - Langlands.RealCoveringGroups.exists_pseudospherical_extension_of_geometricallyAlmostSimple
verification:
  alignment: pending
---

# Pseudospherical compact extension on the original split Cartan

**Proposition.** Retain the hypotheses of the
[[node:unitary_shimura.normalized_family_on_split_cartan|normalized family on the original split Cartan]].
Suppose that $\mathfrak g$ is simple. Then every irreducible pseudospherical representation $\delta$
of $\widetilde M$ on a finite-dimensional complex vector space $V$ has a
unique smooth irreducible extension to $\widetilde K$ on $V$ of level at
most $1/2$ for the normalized rotations.
Restriction from $\widetilde K$ to $\widetilde M$ induces a bijection
from the isomorphism classes of irreducible pseudospherical compact
representations to the isomorphism classes of irreducible pseudospherical
Cartan representations.

**Proof.** The normalized family on the original split Cartan supplies
the algebraic characters and cocharacters for the normalized root
homomorphisms. Its endpoints generate $\widetilde M$.

The root system of a split Cartan subalgebra of a simple Lie algebra is
irreducible. The real points of $T$ commute since $T$ is a torus. Together
with the Cartan involution and the connected compact covering subgroup
from the normalized family proposition, these are the hypotheses of the
[[node:unitary_shimura.pseudospherical_cartan_compact_extension|compact extension theorem]].
It yields the asserted extension on $V$ with the prescribed restriction,
irreducibility and level. The normalized rotations have period $4\pi$.
The [[node:unitary_shimura.pseudospherical_restriction_classes|restriction theorem]]
therefore gives an injection on isomorphism classes, and the existence of
the extension for every Cartan type proves surjectivity. $\square$


**Corollary.** In the setting of the normalized-family proposition, replace
its assumption that the real Lie algebra is semisimple, and the proposition's
additional simplicity assumption, by geometric almost-simplicity of the
original real algebraic group. Then the same unique compact extensions and
restriction bijection exist. On every representative, the bijection is the
isomorphism class of its actual restriction to \(\widetilde M\).
The compact-real-form hypothesis and the equality
\(B\cap\theta(B)=T(\mathbb R)\) are retained.

**Proof.** The
[[node:unitary_shimura.real_lie_simplicity|original real-Lie-simplicity theorem]]
gives simplicity, hence semisimplicity, of the actual real-point Lie algebra.
The proposition now applies with the original torus, involution, covering
projection and subgroup inclusions. Its representative formula identifies
the bijection with restriction, rather than an unspecified equivalence of
sets. \(\square\)
