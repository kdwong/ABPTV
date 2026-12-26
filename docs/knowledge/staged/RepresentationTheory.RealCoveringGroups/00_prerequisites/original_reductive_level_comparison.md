---
id: unitary_shimura.original_reductive_level_comparison
title: The complete original reductive generator-coroot comparison
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_component_inclusion_comparison
  - unitary_shimura.original_component_root_family
  - unitary_shimura.reductive_level_coroot_set
  - unitary_shimura.reductive_cartan_root_system
  - unitary_shimura.compact_differential_derived_ideal
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalDerivedComponentComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveLevelComparison
  declarations:
    - Langlands.RealCoveringGroups.original_derived_component_levelCorootSet_comparisons
    - Langlands.RealCoveringGroups.original_reductive_levelCorootSet_comparisons
verification: {}
---

# The complete original reductive generator-coroot comparison

Let \(G\) be the original real Lie group, \(K\) the original connected
compact source and \(p:K\to G\) its original smooth homomorphism, with
image fixed by the original group involution and differential image the
full fixed algebra. Assume the original faithful smooth linear realization,
reductive Lie algebra, split center and derived Cartan involution. Let
\(\mathfrak a\) be the prescribed negated split Cartan with its unchanged
normalized homomorphisms \(\phi_\alpha\), and let \(\mathfrak b\) be
the prescribed fundamental Cartan. Let \(D\) be the literal global tested
coroot set, defined through the original derived and simple ideals.

**Theorem.** For every original split root \(\alpha\), there are
\(T\in D\) and original \(k\in K\) with
\(T=\pm\operatorname{Ad}(p(k))(iZ_\alpha)\). Conversely, every
\(T\in D\) has such an expression for some original split root and
original compact element.

**Proof.** The original roots restrict bijectively to the derived Cartan,
and every original root homomorphism factors through the actual derived
ideal. Each derived root space belongs to one and only one original simple
ideal. The original component root embedding restricts the same normalized
homomorphism to that ideal. Apply the complete original component inclusion
comparison. Its coroot lies in the corresponding contribution to the
literal global union, proving the forward assertion. For the converse,
choose the original simple-ideal contribution containing the given coroot.
The component comparison supplies a component root; its original root
embedding and the inverse derived root bijection give the required original
split root. The composite original inclusion sends its unchanged normalized
generator to the original ambient generator. \(\square\)
