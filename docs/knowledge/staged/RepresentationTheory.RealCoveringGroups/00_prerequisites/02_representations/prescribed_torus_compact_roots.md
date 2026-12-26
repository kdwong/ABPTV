---
id: unitary_shimura.prescribed_torus_compact_roots
title: The prescribed maximal torus and the reductive compact roots
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.maximal_torus_lie_centralizer
  - unitary_shimura.reductive_compact_root_geometry
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PrescribedTorusCompactRoots
  declarations:
    - Langlands.RealCoveringGroups.fixedPart_centralizes_iff_mem_of_prescribed_maximal_torus
    - Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_prescribed_maximal_torus
    - Langlands.RealCoveringGroups.exists_compact_rootSystem_of_prescribed_maximal_torus
verification: {}
---

# The prescribed maximal torus and the reductive compact roots

Let \(K\) be a finite-dimensional real Lie group admitting a smooth
homomorphism with finite kernel into the units of a real Banach algebra.
Let \(T\) be the prescribed maximal torus, regarded as a connected
abelian Lie subgroup, maximal among closed connected abelian subgroups
of \(K\). Let \(j:T\to K\) be its original smooth inclusion.

Let \(\mathfrak g\) be a finite-dimensional reductive real Lie algebra
and let \(\theta\) act by minus one on its center and as a Cartan
involution on its derived algebra. Suppose that
\(d:\operatorname{Lie}(K)\to\mathfrak g\) is injective with image
\(\mathfrak g^\theta\). Let \(\mathfrak b\) be the prescribed
fundamental Cartan, so that
\(d^{-1}\mathfrak b=\operatorname{im}(dj_1)\).

**Theorem.** The fixed part of \(\mathfrak b\) is self-centralizing
in \(\mathfrak g^\theta\). The original inverse-image subalgebra
\((d^{-1}\mathfrak b)_{\mathbb C}\) is a compact Cartan. Its original
root span carries its reduced crystallographic root system, paired with
the actual derived Cartan. Every prescribed base has a compatible element
of the original compact Cartan, on which each root evaluates to its integer
height.

**Proof.** Let \(X\in\operatorname{Lie}(K)\) have image centralizing
the fixed part of \(\mathfrak b\). Injectivity of \(d\) shows that
\(X\) centralizes \(\operatorname{im}(dj_1)\). The maximal-torus
Lie-centralizer theorem implies that \(X\) belongs to that image.
The converse follows from commutativity of a Cartan subalgebra in a
reductive Lie algebra. This proves the self-centralizing condition without
assuming semisimplicity of \(\mathfrak g\). Apply the reductive compact
root geometry theorem to the same original differential and inverse image.
\(\square\)
