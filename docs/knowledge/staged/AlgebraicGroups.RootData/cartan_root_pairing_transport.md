---
id: root_data.cartan_root_pairing_transport
title: Root-pairing equivalence under original Cartan transport
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.lie_root_system
  - root_data.lie_equiv_cartan_roots
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.CartanRootPairingTransport
  declarations:
    - Langlands.RootData.exists_rootPairingEquiv_preserving_involution_signs
verification: {}
---

# Root-pairing equivalence under original Cartan transport

Let \(L\) be a finite-dimensional complex Lie algebra with nondegenerate
Killing form, and let \(\mathfrak a,\mathfrak b\) be Cartan subalgebras.
Let \(c\) be an actual automorphism of \(L\) with
\(c(\mathfrak a)=\mathfrak b\). Let \(\Theta\) be an automorphism
commuting with \(c\).

**Proposition.** The original root pairings of the two Cartans are
equivalent. On roots the induced bijection sends \(\alpha\) to
\(\alpha\circ(c|_{\mathfrak a})^{-1}\); on coroots it sends
\(\alpha^\vee\) to \(c(\alpha^\vee)\). It preserves the original
canonical root lengths, carries each original root space onto the
corresponding root space, and preserves every scalar by which
\(\Theta\) acts on that root space.

**Proof.** Write \(e=c|_{\mathfrak a}\). Use the inverse dual map
\((e^{-1})^*\) on weights and \(e^{-1}\) on coweights. These maps
are mutually transposed for the original evaluation pairing. The existing
root-space transport gives a bijection of root indices. Applying \(c\)
to the bracket equation of a nonzero root vector proves that its root
functional is exactly \(\alpha\circ e^{-1}\). The actual coroot
transport proves the coweight identity. Thus these maps define the stated
root-pairing equivalence. The canonical-length and root-space identities
are the corresponding original Cartan transport identities. Commutation
with \(\Theta\) preserves its scalar action on every root space.
\(\square\)
