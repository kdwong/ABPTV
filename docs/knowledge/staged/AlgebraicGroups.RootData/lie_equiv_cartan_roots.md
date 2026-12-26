---
id: root_data.lie_equiv_cartan_roots
title: Original Cartan roots under a Lie isomorphism
kind: theorem
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.lie_root_system
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
    - LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanScalars
  declarations:
    - Langlands.RootData.isCartanSubalgebra_map_of_lieEquiv
    - Langlands.RootData.isTriangularizable_map_of_lieEquiv
    - Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv
    - Langlands.RootData.exists_rootPairingEquiv_intertwining_scalar_actions
verification: {}
---

# Original Cartan roots under a Lie isomorphism

Let \(F\) be a field of characteristic zero. Let
\(c:\mathfrak l_1\to\mathfrak l_2\) be a Lie isomorphism between
finite-dimensional Lie algebras with nondegenerate Killing forms. Let
\(\mathfrak a_j\subseteq\mathfrak l_j\) be splitting Cartans, and
suppose \(c(\mathfrak a_1)=\mathfrak a_2\).

**Theorem.** The restricted Cartan isomorphism induces an isomorphism of
the original root pairings. Its index bijection sends a root \(\alpha\)
to \(\alpha\circ c^{-1}\), sends its original root space by \(c\),
and sends its canonical coroot to \(c(\alpha^\vee)\). It preserves the
canonical root lengths. If \(\Theta_j\) are automorphisms satisfying
\(c\Theta_1=\Theta_2c\), it preserves every scalar by which
\(\Theta_j\) acts on a corresponding root space.

**Proof.** A nonzero original root vector transports to a nonzero vector
with weight \(\alpha\circ c^{-1}\), and the inverse isomorphism gives
the inverse root correspondence. Transport a normalized opposite-root
triple. Its semisimple element is the canonical coroot of the transported
root, by the uniqueness of the coroot in a normalized triple. Evaluation
then preserves every integral Cartan pairing. The canonical positive form
is the sum of the products of these integral pairings, so its root lengths
are preserved. The restricted Cartan map, its inverse, and its inverse dual
give the actual root-pairing isomorphism. The intertwining identity gives
the assertion about scalar actions on root spaces. \(\square\)
