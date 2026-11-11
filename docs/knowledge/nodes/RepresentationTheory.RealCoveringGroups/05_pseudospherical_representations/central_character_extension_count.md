---
id: unitary_shimura.central_character_extension_count
title: Number of extensions of a central character
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.finite_central_character
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount
  declarations:
  - Langlands.RealCoveringGroups.exists_genuine_character_trivial_on_iff
  - Langlands.RealCoveringGroups.natCard_character_extensions
  - Langlands.RealCoveringGroups.natCard_irreducible_classes_of_central_character_restriction
  - Langlands.RealCoveringGroups.index_map_center_projection
verification:
  alignment: pending
---

# Number of extensions of a central character

**Lemma.** Let \(Z\) be a finite abelian group, let \(L\leq Z\), and
let \(z\in Z\) satisfy \(z^2=1\). There is a character
\(\chi:Z\to\mathbb C^\times\) with \(\chi(z)=-1\) and \(\chi|_L=1\)
if and only if \(z\notin L\).

**Proof.** If such a character exists, then \(z\notin L\). Conversely,
if \(z\notin L\), its class in \(Z/L\) has order two. Characters of
the finite abelian group \(Z/L\) separate its points, so some character
takes a value different from \(1\) on that class. Its value is therefore
\(-1\). Pull this character back along \(Z\to Z/L\). \(\square\)

**Lemma.** Let \(Z\) be a finite abelian group, \(H\leq Z\), and
\(\lambda:H\to\mathbb C^\times\) a character. Then
\[
\bigl|\{\chi:Z\to\mathbb C^\times\mid \chi|_H=\lambda\}\bigr|=[Z:H].
\]

**Proof.** Finite abelian duality implies that the restriction homomorphism
\(\widehat Z\to\widehat H\) is surjective and that its kernel is
\(\widehat{Z/H}\). Multiplication by an extension of \(\lambda\) gives a
bijection from the kernel to the fiber over \(\lambda\). Finite abelian
duality gives \(|\widehat{Z/H}|=|Z/H|\). \(\square\)

**Corollary.** Let \(D\to A\) be a central double cover of a finite
abelian group and let \(z\) be its nontrivial kernel element. If
\(H\leq Z(D)\) contains \(z\) and \(\lambda(z)=-1\), then there are
\([Z(D):H]\) isomorphism classes of irreducible representations of \(D\)
whose central character restricts to \(\lambda\). Moreover, if \(Z_0\)
is the image of \(Z(D)\) in \(A\) and \(\bar H\) is the image of \(H\),
then \([Z(D):H]=[Z_0:\bar H]\).

**Proof.** Every extension is genuine because it takes the value \(-1\)
at \(z\). The finite central-character theorem gives one irreducible
isomorphism class per extension. The projection from \(Z(D)\) onto
\(Z_0\) has kernel contained in \(H\), so it identifies the two quotient
groups. \(\square\)
