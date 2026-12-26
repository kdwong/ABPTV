---
id: unitary_shimura.original_derived_ideal_inclusions
title: Original derived ideals inside the original reductive algebra
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.semisimple_root_normalization
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalDerivedIdealInclusions
  declarations:
    - Langlands.RealCoveringGroups.exists_ambient_ideal_of_derived_ideal
verification: {}
---

# Original derived ideals inside the original reductive algebra

Let \(\mathfrak g\) be a finite-dimensional reductive real Lie algebra,
\(\mathfrak d=[\mathfrak g,\mathfrak g]\), and \(I\) an ideal of
\(\mathfrak d\). Let \(j:\mathfrak d\hookrightarrow\mathfrak g\)
be the original inclusion.

**Theorem.** The original vector subspace \(j(I)\) is an ideal of
\(\mathfrak g\). Restriction of \(j\) is a Lie isomorphism from \(I\)
onto \(j(I)\).

**Proof.** Write \(X=Z+Y\), with \(Z\in\mathfrak z(\mathfrak g)\)
and \(Y\in\mathfrak d\). For \(U\in I\), one has
\([X,j(U)]=j([Y,U])\in j(I)\). Thus \(j(I)\) is an ideal.
The restriction of the injective Lie homomorphism \(j\) to its image is
bijective and preserves brackets, proving the second assertion. \(\square\)
