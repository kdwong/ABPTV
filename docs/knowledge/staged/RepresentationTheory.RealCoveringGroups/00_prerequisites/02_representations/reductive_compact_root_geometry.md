---
id: unitary_shimura.reductive_compact_root_geometry
title: Compact root geometry for a reductive ambient algebra
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.compact_differential_derived_ideal
  - unitary_shimura.compact_fixed_cartan
  - unitary_shimura.compact_root_system_and_base
  - unitary_shimura.compact_root_reflection
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCompactRootGeometry
  declarations:
    - Langlands.RealCoveringGroups.isCartanSubalgebra_comap_of_reductive_fixed_range
    - Langlands.RealCoveringGroups.exists_reductive_compact_rootSystem_with_base_element
verification: {}
---

# Compact root geometry for a reductive ambient algebra

Let $`\mathfrak g`$ be a finite-dimensional real Lie algebra with central
radical, and let $`\theta`$ be an involutive Lie automorphism acting
by minus one on its center. Suppose that its restriction to
$`\mathfrak d=[\mathfrak g,\mathfrak g]`$ is a Cartan involution.
Let $`d:\mathfrak u\to\mathfrak g`$ be an injective homomorphism
onto the fixed algebra. Let $`\mathfrak b`$ be a Cartan subalgebra
whose fixed part is self-centralizing in the fixed algebra, and put
$`\mathfrak a=(d^{-1}\mathfrak b)_{\mathbb C}`$.

**Theorem.** The subalgebra $`\mathfrak a`$ is a Cartan subalgebra
of $`\mathfrak u_{\mathbb C}`$. Its original roots form a reduced
crystallographic root system on their original span, paired with the
actual derived Cartan of $`\mathfrak u_{\mathbb C}`$. For every
prescribed base there is an element of $`\mathfrak a`$ on which all
roots evaluate to their integer heights.

Suppose, moreover, that $`\mathfrak u`$ is the actual Lie algebra of
a finite-dimensional real Lie group $`K`$ admitting a smooth
homomorphism with finite kernel into the units of a real Banach algebra.
For every family of original compact roots positive on one Cartan element,
there are reflection representatives in $`K^0`$ and one real linear
functional positive on all the corresponding coroots. These representatives
act on the whole original complex compact Cartan by their usual reflection
formulas and normalize that same Cartan.

**Proof.** Restrict the codomain of the original map $`d`$ to
$`\mathfrak d`$. The preceding derived-ideal proposition identifies
its image with the actual fixed algebra in $`\mathfrak d`$, transfers
the self-centralizing condition, and leaves the inverse-image Cartan
unchanged. The derived ideal has nondegenerate Killing form. Apply the
semisimple fixed-Cartan and original-root-system theorems to this restricted
map. Apply the compact reflection theorem to the same original group
$`K`$; its exponential representatives require no alteration of that
group. The inverse-image equality returns all assertions to
$`\mathfrak a`$. $`\square`$
