---
id: unitary_shimura.original_reductive_highest_weight
title: Highest-weight level on the original connected compact source
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.original_reductive_test_set_geometry
  - unitary_shimura.reductive_compact_normalizer
  - unitary_shimura.reductive_prescribed_highest_weight_level
  - unitary_shimura.compact_cartan_pullback
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveHighestWeight
  declarations:
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_original_reductive_highestWeight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Highest-weight level on the original connected compact source

Retain the original reductive group, connected compact source, full fixed
differential range, normalized split root family and prescribed fundamental
Cartan of the complete original reductive comparison. Suppose the original
compact projection has finite kernel. Let \(\gamma_\alpha\) be its
prescribed smooth one-parameter subgroups, with period \(4\pi\), whose
projected differential generators are the original \(Z_\alpha\).
Let \(\sigma\) be a smooth irreducible finite-dimensional complex
representation of this original connected compact source.

Let \(\mathfrak t\) be the inverse image of the prescribed fundamental
Cartan under the actual compact differential, let \(D\) be the inverse
image in \(\mathfrak t_{\mathbb C}\) of the literal original reductive
tested coroot set, and choose positive roots of the original compact
root system. Let \(\lambda\) be the weight of a highest-weight vector
for these positive roots.

**Theorem.** For every \(c\geq0\), the level of \(\sigma\), measured
by the original \(\gamma_\alpha\), is at most \(c\) if and only if
\(\operatorname{Re}\lambda(H)\leq c\) for every \(H\in D\).
For every \(H\in D\), one has \(\lambda(H)\in\tfrac12\mathbb Z\).

**Proof.** The original differential is injective and gives the stated
inverse-image Cartan. Pull the complete original reductive adjoint
comparisons back through this same differential. The literal global set
is finite and closed under negation. Its elements are imaginary multiples
of original fixed real Cartan vectors. The original connected compact
normalizer preserves the full fundamental Cartan and its literal tested
set, so its pullback preserves \(D\). Thus every geometric hypothesis of
the reductive prescribed highest-weight comparison has been established
for the original objects. The original four-pi periods give its arithmetic
hypothesis. Apply that theorem to the prescribed highest-weight vector.
\(\square\)

**Formal proof status.** The full original connected compact application is
verified in `OriginalReductiveHighestWeight.lean`, with its original complete
type and ten independent universe parameters checked by a separate kernel
equality gate. Its transitive axiom report contains only `propext`,
`Classical.choice` and `Quot.sound`. The original double-cover constituent
application is also verified in the highest-weight level theorem.
