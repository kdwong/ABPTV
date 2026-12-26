---
id: unitary_shimura.original_component_root_family
title: The original normalized root family in its original simple ideals
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - root_data.root_simple_ideal
  - root_data.ideal_cartan_roots
  - unitary_shimura.cartan_involution_ideals
  - unitary_shimura.normalized_root_homomorphisms
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalComponentRootFamily
  declarations:
    - Langlands.RealCoveringGroups.exists_original_component_root_family
verification: {}
---

# The original normalized root family in its original simple ideals

Let \(\mathfrak d\) be a finite-dimensional real semisimple Lie algebra,
\(\vartheta\) a Cartan involution, and \(\mathfrak a\) a split Cartan
negated by \(\vartheta\). For each original root \(\alpha\), let
\(\phi_\alpha:\mathfrak{sl}_2(\mathbb R)\to\mathfrak d\) be the
prescribed nonzero normalized root homomorphism.

**Theorem.** For every original simple ideal \(I\), put
\(\mathfrak a_I=\mathfrak a\cap I\). The original component root embedding
\(r_I:\Phi(\mathfrak d_I,\mathfrak a_I)\hookrightarrow
\Phi(\mathfrak d,\mathfrak a)\) has the following properties.

1. The homomorphism \(\phi_{r_I(\beta)}\) takes values in \(I\).
   Its restriction to this codomain is normalized for \(\beta\), with
   the original restricted involution and unchanged compact generator.
2. Every original root is \(r_I(\beta)\) for a unique original simple
   ideal \(I\) and a unique component root \(\beta\).

**Proof.** The root-space equality under the original ideal inclusion puts
\(\phi_{r_I(\beta)}(E)\) in \(I\). Involution stability puts
\(\phi_{r_I(\beta)}(F)=-\vartheta\phi_{r_I(\beta)}(E)\) in \(I\).
Their bracket is the original image of \(H\), so that image is also in
\(I\). The three standard elements span \(\mathfrak{sl}_2\).
Restriction of the codomain therefore gives the asserted unchanged
homomorphism and normalization.

For coverage, choose the unique simple ideal containing an original
nonzero root space. Restriction of its root to \(\mathfrak a_I\) is
nonzero: the complementary Cartan commutes with this ideal, so vanishing
on \(\mathfrak a_I\) would imply vanishing on the whole Cartan. A nonzero
original root vector consequently defines a component root. Its extension
has the same original nonzero root vector, and hence the same root.
Uniqueness follows from disjointness of distinct original simple ideals
and injectivity of each original component root embedding. \(\square\)
