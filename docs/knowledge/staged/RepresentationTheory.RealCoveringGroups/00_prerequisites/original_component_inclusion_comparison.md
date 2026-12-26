---
id: unitary_shimura.original_component_inclusion_comparison
title: Component comparison through the original derived inclusion
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_derived_ideal_inclusions
  - unitary_shimura.original_ideal_level_coroot_comparison
  - root_data.lie_equiv_cartan_roots
  - unitary_shimura.highest_weight_tested_root_transport
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalComponentInclusionComparison
  declarations:
    - Langlands.RealCoveringGroups.original_component_inclusion_levelCorootSet_comparisons
verification: {}
---

# Component comparison through the original derived inclusion

Retain the original group, connected compact source and reductive hypotheses
of the complete original simple-ideal comparison. Put
\(\mathfrak d=[\mathfrak g,\mathfrak g]\). Let \(I\) be an original
simple ideal of \(\mathfrak d\), with its original split Cartan,
fundamental Cartan, restricted involution and normalized homomorphisms.
Write \(j:I\hookrightarrow\mathfrak g\) for the composite original
inclusions, and \(D_I\) for the literal intrinsic component coroot set.

**Theorem.** Every original component generator \(Z_\alpha\) has
\(T\in D_I\) and original \(k\) satisfying
\(j_{\mathbb C}(T)=\pm\operatorname{Ad}(p(k))(i j(Z_\alpha))\).
Conversely, every \(T\in D_I\) has such an expression.

**Proof.** The actual image \(j(I)\) is an ideal of the original ambient
algebra. The original inclusion gives a Lie isomorphism \(I\simeq j(I)\).
Transport the prescribed split Cartan, fundamental Cartan, involution and
normalized root homomorphisms through that isomorphism. The Cartan
properties, splitting, normalized identities and fixed-part centralizer
condition are preserved. The complete original-ideal comparison therefore
applies to \(j(I)\). Original Cartan root-pairing transport identifies
its literal tested coroot set with the image of \(D_I\), and the original
inclusion identities give exactly the two asserted ambient formulas.
\(\square\)

**Formal proof status.** The complete comparison has passed its module check.
Its axiom report contains only `propext`, `Classical.choice` and `Quot.sound`.
Admission with the completed dependency cluster remains pending.
