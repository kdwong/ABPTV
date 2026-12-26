---
id: unitary_shimura.original_ideal_weyl_transport
title: Weyl transport of the original normalized ideal generators
kind: proposition
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_ideal_compact_rotations
  - unitary_shimura.normalized_generators_weyl_transport
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealWeylTransport
  declarations:
    - Langlands.RealCoveringGroups.exists_compact_conjugates_ideal_generators_of_reflection
    - Langlands.RealCoveringGroups.exists_compact_conjugates_ideal_generators_of_weyl
    - Langlands.RealCoveringGroups.exists_compact_conjugates_ideal_generators_of_rootLength_eq
verification: {}
---

# Weyl transport of the original normalized ideal generators

Use the original groups, ideal and involutions of the compact ideal rotation
proposition. Let \(\mathfrak a\) be a split Cartan of the original ideal
\(I\), negated by \(\theta_I\). Fix the original nonzero normalized
homomorphisms \(\phi_\alpha:\mathfrak{sl}_2(\mathbb R)\to I\)
for all its roots, and put \(Z_\alpha=\phi_\alpha(E-F)\).

**Proposition.** For each root reflection \(s_\beta\), there is one
\(k\in K\) such that
\[
\operatorname{Ad}(p(k))Z_\alpha=\pm Z_{s_\beta\alpha}
\quad\text{for every root }\alpha.
\]
For every Weyl element \(w\) and every root \(\alpha\), some original
\(k\in K\) satisfies
\(\operatorname{Ad}(p(k))Z_\alpha=\pm Z_{w\alpha}\).
If the component is irreducible and \(\alpha,\delta\) have equal
lengths, some original \(k\in K\) satisfies
\(\operatorname{Ad}(p(k))Z_\alpha=\pm Z_\delta\).
All displayed vectors are included into the unchanged ambient Lie algebra.

**Proof.** The original compact ideal reflection restricts to
\(s_\beta\) on the split Cartan and commutes with the original
involution. Transport of \(\phi_\alpha\) therefore gives a nonzero
normalized homomorphism for \(s_\beta\alpha\). Uniqueness up to
simultaneous sign gives the first assertion. The Weyl group is generated
by its root reflections, so multiplication of the corresponding original
compact elements proves the second assertion; signs multiply in the
same way. In a finite irreducible root system, two roots of equal length
belong to the same Weyl orbit. This gives the last assertion. \(\square\)
