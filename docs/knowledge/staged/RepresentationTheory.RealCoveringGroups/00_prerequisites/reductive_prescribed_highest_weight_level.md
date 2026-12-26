---
id: unitary_shimura.reductive_prescribed_highest_weight_level
title: Prescribed highest-weight comparison for a reductive ambient algebra
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.prescribed_highest_weight_level_comparison
  - unitary_shimura.compact_differential_derived_ideal
  - unitary_shimura.reductive_compact_root_geometry
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductivePrescribedHighestWeightLevel
  declarations:
    - Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_prescribed_highestWeight_of_reductive_comparisons
verification: {}
---

# Prescribed highest-weight comparison for a reductive ambient algebra

Let \(K\) be a connected real Lie group with faithful finite-kernel smooth
linear realization, and let \(\sigma\) be a smooth irreducible
finite-dimensional complex representation. Let \(d:\mathfrak k\hookrightarrow
\mathfrak g\) have image the fixed algebra of an involution of a
finite-dimensional reductive real algebra \(\mathfrak g\). Suppose the
involution negates the center and is Cartan on the derived ideal. Let
\(\mathfrak b\) be a fundamental Cartan with self-centralizing fixed part.
Put \(\mathfrak t=d^{-1}(\mathfrak b)\).

Let \(D\subseteq\mathfrak t_{\mathbb C}\) be finite, closed under
negation, imaginary, and invariant under the original compact Cartan
normalizer. Suppose its elements compare in both directions, up to sign
and original adjoint conjugacy, with the compact generators of prescribed
one-parameter subgroups of period \(4\pi\). Fix a positive base of the
original compact root system and a highest-weight vector of weight \(\lambda\).

**Theorem.** For every \(c\geq0\), all prescribed compact-generator
eigenvalues have absolute value at most \(c\) if and only if
\(\operatorname{Re}\lambda(H)\leq c\) for every \(H\in D\).
Moreover, \(\lambda(H)\in\tfrac12\mathbb Z\) for every \(H\in D\).

**Proof.** The actual differential factors through the original derived
ideal. Its fixed image and the inverse image of the original Cartan are
unchanged. The fixed-part centralizer condition restricts to the original
derived Cartan. Apply the prescribed semisimple highest-weight comparison
to this factorization and rewrite the identical original compact Cartan.
\(\square\)

**Scope.** This comparison uses the stated adjoint hypotheses.
